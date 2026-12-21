module

public import FreeCenter.Units.Observe

/-! A unit fixing a finite-dimensional subspace pointwise, with
prescribed action on a pair independent modulo that subspace.
See `thm:units`, Step 1. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Independence

variable {K V U : Type*} [DivisionRing K] [AddCommGroup V] [AddCommGroup U]
    [Module K V] [Module K U]


theorem Mod.mono {W W' : Submodule K V} (h : W ≤ W') {x y}
    (hi : Mod W' x y) : Mod W x y :=
  mod_iff.mpr (fun a b he => mod_iff.mp hi a b (h he))

theorem Mod.swap {W : Submodule K V} {x y} (h : Mod W x y) : Mod W y x :=
  LinearIndependent.pair_symm_iff.mp h

theorem Mod.plus {W : Submodule K V} {x y} (h : Mod W x y) : Mod W x (y+x) := by
  rw [Mod,add_comm,map_add,LinearIndependent.pair_add_right_iff]
  exact h

theorem Mod.basis {W : Submodule K V} {x y} (h : Mod W x y) {J : Type*}
    (B : Module.Basis J K W) :
    LinearIndependent K (Sum.elim (fun j => (B j).val) ![x,y]) := by
  refine B.linearIndependent.sumElim_of_quotient _ ?_
  have he : Submodule.Quotient.mk ∘ ![x,y] = ![W.mkQ x,W.mkQ y] := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  exact h

end Independence

namespace Twins
variable {k : Type v} [Field k] (T : Twins.{u} k)

open Independence

theorem fix_and_add (ht : T.UnitTransitive)
    {W : Submodule T.Δᵐᵒᵖ T.A} [Module.Finite T.Δᵐᵒᵖ W] {v w : T.A}
    (h : Mod W v w) : ∃ r : T.Rˣ, (∀ a ∈ W, (r : T.R) • a = a) ∧
      (r : T.R) • v = v ∧ (r : T.R) • w = w+v := by
  let B := Module.finBasis T.Δᵐᵒᵖ W
  obtain ⟨r,hr⟩ := ht.finite _ _ (h.basis B) (h.plus.basis B)
  have he : (T.operator r).domRestrict W = W.subtype := B.ext (fun j => hr (.inl j))
  exact ⟨r,fun a ha => LinearMap.congr_fun he ⟨a,ha⟩,hr (.inr 0),hr (.inr 1)⟩

theorem scalar_operator {u : T.Rˣ} (hu : T.inR u ∈ Scalars k T.D) :
    ∃ c : T.Δᵐᵒᵖ, ∀ v : T.A, (u : T.R) • v = c • v := by
  obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp
    (show (T.inR u : T.D) ∈ (algebraMap k T.D).fieldRange from hu)
  have he : (u : T.R) = T.i (algebraMap k T.E a) :=
    T.full.injective (ha.symm.trans (T.inE.commutes a).symm)
  have hf : algebraMap k T.E a ∈ T.fixedField := T.σ.commutes a
  refine ⟨MulOpposite.op ⟨_,T.fixed_scalar hf⟩,fun v => ?_⟩
  rw [he,T.smul_E,T.right_smul]
  change T.f _ * v = v * T.f (algebraMap k T.E a)
  rw [T.f.commutes,Algebra.commutes]

theorem nonscalar_movement {W : Submodule T.Δᵐᵒᵖ T.A} {x y : T.A}
    (hi : Mod W x y) {u : T.Rˣ} (hu : (u : T.R) • y = y+x) :
    T.inR u ∉ Scalars k T.D := by
  intro hs
  obtain ⟨c,hc⟩ := T.scalar_operator hs
  rw [hc] at hu
  have he : (1 : T.Δᵐᵒᵖ) • x + (1-c) • y ∈ W := by
    rw [sub_smul,one_smul,one_smul,hu,← add_sub_assoc,add_comm x,sub_self]
    exact zero_mem _
  exact one_ne_zero (mod_iff.mp hi _ _ he).1

theorem find_shear (h : T.Rich) (ht : T.UnitTransitive) (ho : T.Observation)
    {p q : T.R} (hp : p ≠ 0) (hn : T.ofR p * (T.ofR q)⁻¹ ∉ (algebraMap k T.D).fieldRange)
    (W : Submodule T.Δᵐᵒᵖ T.A) [Module.Finite T.Δᵐᵒᵖ W] :
    ∃ (r : T.Rˣ) (v w : T.A), (∀ a ∈ W, (r : T.R) • a = a) ∧
      (r : T.R) • v = v ∧ (r : T.R) • w = w+v ∧ p • w = q • v ∧
      Mod (W.map (T.operator p)) (p • v) (q • v) := by
  obtain ⟨v,hv⟩ := ho p q hn (W.map (T.operator p))
  obtain ⟨w,hw⟩ := (T.operator_properties h.diff hp).1 (q • v)
  have hi : Mod W v w := by
    apply mod_iff.mpr
    intro a b hab
    apply mod_iff.mp hv a b
    exact Submodule.mem_map.mpr ⟨_,hab,by rw [map_add,map_smul _ a,map_smul _ b,hw]; rfl⟩
  obtain ⟨r,hr,h₀,h₁⟩ := T.fix_and_add ht hi
  exact ⟨r,v,w,hr,h₀,h₁,hw,hv⟩


def inNR (h : T.Rich) : T.Rˣ →* T.N :=
  T.inR.codRestrict _ (T.contains_R h)

theorem inNR_val (h : T.Rich) (r) : (T.inNR h r).val = T.inR r := rfl
theorem inNR_injective (h : T.Rich) : Function.Injective (T.inNR h) :=
  fun _ _ he => Units.map_injective (f := T.ofR.toMonoidHom) T.full.injective
    (congrArg Subtype.val he)

/-- Choose a right fraction for an element in the zero degree group. -/
theorem zero_fraction (h : T.Rich) (x : T.N) :
    ∃ p q : T.R, p ≠ 0 ∧ q ≠ 0 ∧ T.alt.degree p = T.alt.degree q ∧
      (x.val : T.D) * T.ofR q = T.ofR p := by
  obtain ⟨q,p,hq,he⟩ := T.right_fractions x.val
  have hp : p ≠ 0 := by
    intro hz
    exact mul_ne_zero x.val.ne_zero ((map_ne_zero_iff T.ofR T.full.injective).mpr hq)
      (he.trans (hz ▸ map_zero _))
  have hd := T.degree_quotient hq he
  rw [(degree_eq_zero T.χ).mpr ((T.kernel h).symm ▸ x.prop)] at hd
  exact ⟨p,q,hp,hq,by omega,he⟩

theorem scalar_fraction {x : T.Dˣ} (hx : x ∉ Scalars k T.D) {p q : T.R} (hq : q ≠ 0)
    (he : (x : T.D)*T.ofR q = T.ofR p) :
    T.ofR p*(T.ofR q)⁻¹ ∉ (algebraMap k T.D).fieldRange := by
  rw [← he,mul_inv_cancel_right₀ ((map_ne_zero_iff T.ofR T.full.injective).mpr hq)]
  exact hx

open scoped commutatorElement

theorem conjugate_ratio {x : T.Dˣ} {p q : T.R} {u v r : T.Rˣ}
    (hq : q ≠ 0) (he : (x : T.D)*T.ofR q = T.ofR p)
    (hu : p*r = u*p) (hv : q*r = v*q) :
    MulAut.conj x (T.inR v) = T.inR u := by
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
  apply Units.ext
  apply mul_right_cancel₀ ((map_ne_zero_iff T.ofR T.full.injective).mpr hq)
  rw [Units.val_mul,Units.val_mul,inR_val,inR_val,mul_assoc,← map_mul,← hv,
    map_mul,← mul_assoc,he,← map_mul,hu,map_mul,mul_assoc,he]

theorem short_unit (h : T.Rich) (ht : T.UnitTransitive) (ho : T.Observation)
    {x : T.N} (hx : x.val ∉ Scalars k T.D) :
    ∃ m : T.Rˣ, T.inR m ∉ Scalars k T.D ∧ ConjugateLength x 2 (T.inNR h m) := by
  obtain ⟨p,q,hp,hq,_,he⟩ := T.zero_fraction h x
  let W := (T.operator p).ker ⊔ (T.operator q).ker
  have := (T.operator_properties h.diff hp).2.1
  have := (T.operator_properties h.diff hq).2.1
  obtain ⟨r,a,b,hr,ha,hb,hab,hi⟩ :=
    T.find_shear h ht ho hp (T.scalar_fraction hx hq he) W
  obtain ⟨u,hu⟩ := T.unit_ratio h hp hp rfl (u := r)
    (fun z hz => by rw [hr z (Submodule.mem_sup_left hz),hz])
  obtain ⟨v,hv⟩ := T.unit_ratio h hq hq rfl (u := r)
    (fun z hz => by rw [hr z (Submodule.mem_sup_right hz),hz])
  refine ⟨u*v⁻¹,T.nonscalar_movement hi ?_,?_⟩
  · have h₁ : (v : T.R) • q • a = q • a := by
      rw [← mul_smul,← hv,mul_smul,ha]
    have h₂ : (↑v⁻¹ : T.R) • q • a = q • a := by
      conv_lhs => rhs; rw [← h₁]
      rw [← mul_smul,Units.inv_mul,one_smul]
    rw [Units.val_mul,mul_smul,h₂,← hab,← mul_smul,← hu,mul_smul,hb,smul_add]
  have hm : T.inNR h (u*v⁻¹) = ⁅x,T.inNR h v⁆ := by
    apply Subtype.ext
    rw [commutatorElement_def,← MulAut.conj_apply]
    change T.inR (u*v⁻¹) = MulAut.conj x.val (T.inR v) * (T.inR v)⁻¹
    rw [T.conjugate_ratio hq he hu hv,map_mul,map_inv]
  rw [hm]
  simpa only [map_one,MulAut.one_apply] using ConjugateLength.comm_left x 1 (T.inNR h v)

end Twins
end
end FreeCenter
