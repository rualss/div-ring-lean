module

public import FreeCenter.ECCenter
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Rational function fields in a division ring, for `lem:ec`,
`lem:split` and the transcendental conjugations in `thm:gen`. -/

@[expose] public section

namespace FreeCenter

variable {V W k : Type*} [DivisionRing V] [DivisionRing W] [Field k]
  [Algebra k V] [Algebra k W]

/-- Every generated division subring carries the original central scalars. -/
instance generatedAlgebra (k : Type*) [Field k] [Algebra k V] (X : Set V) :
    Algebra k (generated k X) :=
  ((algebraMap k V).codRestrict (generated k X) (scalar_mem_generated k X)).toAlgebra'
    (fun c y => Subtype.ext (Algebra.commutes c (y : V)))

/-- The given inclusion as a k-algebra homomorphism. -/
def generatedMap (k : Type*) [Field k] [Algebra k V] (X : Set V) :
    generated k X →ₐ[k] V where
  toRingHom := (generated k X).subtype
  commutes' _ := rfl

theorem generated_commutative {X : Set V} (h : X.Pairwise Commute) :
    IsMulCommutative (generated k X) := by
  apply Subfield.isMulCommutative_closure
  rintro a (⟨c, rfl⟩ | ha) b (⟨d, rfl⟩ | hb) hn
  · exact Algebra.commutes _ _
  · exact Algebra.commutes _ _
  · exact (Algebra.commutes _ _).symm
  · exact h ha hb hn

/-- Use a commuting family to form an honest field in a division ring. -/
@[instance_reducible] def generatedField (k : Type*) [Field k] [Algebra k V]
    {X : Set V} (h : X.Pairwise Commute) : Field (generated k X) where
  __ := (inferInstance : DivisionRing (generated k X))
  mul_comm := (generated_commutative (k := k) h).is_comm.comm

theorem transcendental_map_iff (i : V →ₐ[k] W) {x : V} :
    Transcendental k (i x) ↔ Transcendental k x := by
  rw [transcendental_iff_injective, transcendental_iff_injective]
  have hi : Function.Injective i := i.toRingHom.injective
  simp only [Function.Injective, Polynomial.aeval_algHom_apply, hi.eq_iff]

theorem transcendental_not_scalar {x : V} (hx : Transcendental k x) :
    x ∉ (algebraMap k V).fieldRange := by
  rintro ⟨a, rfl⟩
  exact hx (isAlgebraic_algebraMap ..)

/-- The converse over an algebraically closed base (`lem:ec`(c)).
The ambient division ring is allowed to be noncommutative. -/
theorem transcendental_of_not_scalar [IsAlgClosed k] {x : V}
    (hx : x ∉ (algebraMap k V).fieldRange) : Transcendental k x := by
  intro ha
  have hm := ha.isIntegral
  have h₁ := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hm)
  have he := minpoly.aeval k x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h₁, (minpoly.monic hm).leadingCoeff,
    Polynomial.C_1, one_mul, Polynomial.aeval_add, Polynomial.aeval_X,
    Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at he
  exact hx ⟨_, (map_neg (algebraMap k V) _).trans he.symm⟩

/-- The rational function field embeds in V with X sent to any
transcendental element. First work in the commutative k(x). -/
theorem rational_embedding {x : V} (hx : Transcendental k x) :
    ∃ f : RatFunc k →ₐ[k] V, f RatFunc.X = x := by
  let _ := generatedField k (V := V) (X := {x}) (Set.pairwise_singleton _ _)
  let t : generated k ({x} : Set V) := ⟨x, subset_generated k _ rfl⟩
  let i := generatedMap k ({x} : Set V)
  have ht : Transcendental k t := (transcendental_map_iff i).mp hx
  let e := RatFunc.algEquivOfTranscendental t ht
  exact ⟨i.comp ((IntermediateField.val _).comp e.toAlgHom),
    congrArg i (RatFunc.algEquivOfTranscendental_X t ht)⟩

theorem ratFunc_generated (k : Type*) [Field k] :
    generated k ({RatFunc.X} : Set (RatFunc k)) = ⊤ := by
  let F := generated k ({RatFunc.X} : Set (RatFunc k))
  have hm (p : Polynomial k) : algebraMap (Polynomial k) (RatFunc k) p ∈ F := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | monomial n a =>
      rw [RatFunc.algebraMap_monomial]
      exact F.mul_mem (scalar_mem_generated k _ a) (F.pow_mem (subset_generated k _ rfl) _)
  apply top_unique
  intro x _
  rw [← RatFunc.num_div_denom x]
  exact F.div_mem (hm _) (hm _)

/-- The conjugacy of arbitrary transcendental elements used in §3 and §5. -/
theorem EC.transcendental_conjugate (h : EC k V) {x y : V}
    (hx : Transcendental k x) (hy : Transcendental k y) :
    ∃ u : Vˣ, ad u x = y := by
  obtain ⟨a, ha⟩ := rational_embedding hx
  obtain ⟨b, hb⟩ := rational_embedding hy
  obtain ⟨u, hu⟩ := h.conjugate a b (Set.finite_singleton _) (ratFunc_generated k)
  exact ⟨u, by rw [← ha, hu, hb]⟩

/-- `lem:ec`(c). -/
theorem EC.nonscalar_conjugate [IsAlgClosed k] (h : EC k V) {x y : V}
    (hx : x ∉ (algebraMap k V).fieldRange) (hy : y ∉ (algebraMap k V).fieldRange) :
    ∃ u : Vˣ, ad u x = y :=
  h.transcendental_conjugate (transcendental_of_not_scalar hx) (transcendental_of_not_scalar hy)

end FreeCenter
