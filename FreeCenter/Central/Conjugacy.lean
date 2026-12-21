module

public import FreeCenter.Central.Finite
public import FreeCenter.UnitGeneration.Generation

/-! The prescribed copy in `prop:findim`, finite-dimensional
conjugacy in `thm:conj`, and the exceptional empty word in
`rem:L1001`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

variable {k : Type v} [Field k] {C : Type z} [DivisionRing C] [Algebra k C]

/-- Every finite-dimensional division k-algebra in the specified
universe admits a k-embedding in C, as assumed in Theorem 3. -/
def Copies (k : Type v) [Field k] (C : Type z) [DivisionRing C] [Algebra k C] : Prop :=
  ∀ (P : Type w) [DivisionRing P] [Algebra k P] [Module.Finite k P], Nonempty (P →ₐ[k] C)

namespace Twins

variable (T : Twins.{u} k) (h : T.Rich) (c : C →ₐ[k] T.E) (hc : ∀ a, T.σ (c a) = c a)
    {P : Type w} [DivisionRing P] [Algebra k P] [Module.Finite k P]

theorem u_coeff {x : T.E} (hx : T.σ x = x) : Commute (T.u : T.D) (T.inE x) := by
  rw [Commute,SemiconjBy,T.u_val,add_mul,mul_add,one_mul,mul_one,T.exchange,hx]

include h hc in
/-- `prop:findim`, second assertion. The given k-map into C is
preserved on every element, including the scalar field. -/
theorem prescribed (i : P →ₐ[k] T.D) (j : P →ₐ[k] C) :
    ∃ d ∈ T.N, ∀ x, ad d (i x) = T.inE (c (j x)) := by
  obtain ⟨a,g,ha⟩ := T.into_E h i
  obtain ⟨b,hb⟩ := h.ecE.conjugate g (c.comp j) (Set.finite_range (Module.finBasis k P))
    finite_generates
  let d := T.inU b * a
  have he (x) : ad d (i x) = T.inE (c (j x)) := by
    rw [show d = _ * a from rfl,ad_mul,ha]
    exact (ad_map T.inE b _).symm.trans (congrArg T.inE (hb x))
  let m := -degree T.χ d
  refine ⟨T.u ^ m * d,?_,?_⟩
  · rw [← T.kernel h,← degree_eq_zero,degree_mul]
    have hh : degree T.χ (T.u ^ m) = m := by
      rw [degree,map_zpow,toAdd_zpow,show (T.χ T.u).toAdd = 1 from T.degree_u h.diff,
        smul_eq_mul,mul_one]
    rw [hh]; exact neg_add_cancel _
  · intro x
    rw [ad_mul,he,ad_eq_iff,Units.val_zpow_eq_zpow_val]
    exact ((T.u_coeff (hc _)).zpow_left₀ _).eq

include h hc in
/-- Two embeddings that have a common copy in C are related by a
conjugation of degree zero. -/
theorem conjugate_embeddings (a b : P →ₐ[k] T.D) (j : P →ₐ[k] C) :
    ∃ u ∈ T.N, ∀ x, ad u (a x) = b x := by
  obtain ⟨d,hd,ha⟩ := T.prescribed h c hc a j
  obtain ⟨e,he,hb⟩ := T.prescribed h c hc b j
  exact ⟨e⁻¹*d,mul_mem (inv_mem he) hd,fun x => by
    rw [ad_mul,ha,← hb,← ad_mul,inv_mul_cancel,ad_one]⟩

include h hc in
/-- `thm:conj`. Arbitrary k-isomorphisms between the two finite
pieces in D, expressed with their two specified embeddings. -/
theorem finite_conjugacy (hC : Copies.{v,w,z} k C)
    {Q : Type*} [DivisionRing Q] [Algebra k Q] [Module.Finite k Q]
    (a : P →ₐ[k] T.D) (b : Q →ₐ[k] T.D) (e : P ≃ₐ[k] Q) :
    ∃ u ∈ T.N, ∀ x, ad u (a x) = b (e x) := by
  obtain ⟨j⟩ := hC P
  exact T.conjugate_embeddings h c hc a (b.comp e.toAlgHom) j

include h hc in
theorem finite_subfields (hC : Copies.{v,u,z} k C) (P Q : Subfield T.D)
    [Algebra k P] [Algebra k Q] [Module.Finite k P] [Module.Finite k Q]
    (hp : ∀ x : k, (algebraMap k P x : T.D) = algebraMap k T.D x)
    (hq : ∀ x : k, (algebraMap k Q x : T.D) = algebraMap k T.D x)
    (e : P ≃ₐ[k] Q) : ∃ d ∈ T.N, ∀ x : P, ad d x = e x :=
  T.finite_conjugacy h c hc hC { toRingHom := P.subtype, commutes' := hp }
    { toRingHom := Q.subtype, commutes' := hq } e

end Twins

namespace Limits

variable {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}
  {L : Limits I} [Nonempty ι]

theorem centralizer_N (L : Limits I) :
    centralizer (Units.val '' (L.twins.N : Set L.twins.Dˣ)) = (algebraMap k L.twins.D).fieldRange := by
  refine le_antisymm ?_ ?_
  · rw [← L.centralizer_E]
    intro x hx
    apply mem_centralizer.mpr
    rintro _ ⟨a,rfl⟩
    by_cases hz : a = 0
    · simp [hz]
    exact mem_centralizer.mp hx _ ⟨_,L.twins.contains_E L.rich (Units.mk0 a hz),rfl⟩
  · rw [← L.center]
    exact centralizer_anti (Set.subset_univ _)

/-- `rem:L1001`. Substitution of r=1 leaves x=u. The common
centralized element c is nonscalar, even in characteristic two. -/
theorem Root.trivial_word (F : L.Root) :
    (L.twins.cD : L.twins.D) ∉ (algebraMap k L.twins.D).fieldRange ∧
    Commute F.Y L.twins.cD ∧ Commute (MulAut.conj L.twins.u F.Y) L.twins.cD ∧
    Subgroup.closure ({F.Y,MulAut.conj L.twins.u F.Y} : Set L.twins.Dˣ) ≠ L.twins.N := by
  have hn : (L.twins.cD : L.twins.D) ∉ (algebraMap k L.twins.D).fieldRange :=
    transcendental_not_scalar ((transcendental_map_iff L.twins.inE).mpr L.c_trans)
  have hy : Commute F.Y L.twins.cD := by
    rw [← L.twins.sD_square,← F.square_Y]
    exact ((Commute.refl _).pow_right _).pow_right _
  have hu : Commute L.twins.u L.twins.cD := commute_one_add L.twins.u_val
    (by rw [← L.twins.sD_square]; exact commute_reflection_sq L.twins.sD_reflect)
  have hz : Commute (MulAut.conj L.twins.u F.Y) L.twins.cD :=
    (hu.mul_left hy).mul_left hu.inv_left
  refine ⟨hn,hy,hz,fun he => hn ?_⟩
  rw [← L.centralizer_N]
  have hs : L.twins.N ≤ Subgroup.centralizer {L.twins.cD} := by
    rw [← he,Subgroup.closure_le]
    rintro _ (rfl | h)
    · exact Subgroup.mem_centralizer_iff.mpr (by rintro _ rfl; exact hy.symm.eq)
    obtain rfl := Set.mem_singleton_iff.mp h
    exact Subgroup.mem_centralizer_iff.mpr (by rintro _ rfl; exact hz.symm.eq)
  apply mem_centralizer.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact congrArg Units.val (Subgroup.mem_centralizer_iff.mp (hs hx) _ rfl).symm

end Limits
end
end FreeCenter
