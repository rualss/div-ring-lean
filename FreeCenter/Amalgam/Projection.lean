module

public import FreeCenter.Amalgam.Columns
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic

/-! A projection needed to separate the two types of final letter
in the amalgam argument of `base:cohn`. -/

@[expose] public section

namespace FreeCenter.Amalgam

private theorem generalized_inverse {K M N : Type*} [DivisionRing K]
    [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N] (T : M →ₗ[K] N) :
    ∃ p : N →ₗ[K] M, ∀ x, T (p (T x)) = T x := by
  obtain ⟨g, hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨f, hf⟩ := T.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr T.range.subtype_injective)
  refine ⟨g.comp f, fun x => ?_⟩
  have he : f (T x) = T.rangeRestrict x := DFunLike.congr_fun hf (T.rangeRestrict x)
  rw [LinearMap.comp_apply, he]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (T.rangeRestrict x))

variable {R : Type*} [Ring R] {n m : Type}

/-- Right linearity over S, independent of the choice of a module
structure on S. -/
def Respects (S : Subring R) (T : (n → R) →+ (m → R)) : Prop :=
  ∀ x a, a ∈ S → T (x ▷ a) = T x ▷ a

/-- Lift through a quotient of right K-spaces. If T reflects membership
in V up to U on X, pT is the identity modulo U on X. Every value of p
belongs to X and p annihilates V. -/
theorem projection [Nontrivial R] (K : Subring R) (hk : ∀ a : K, IsUnit a ∨ a = 0)
    {X U : AddSubgroup (n → R)} {V : AddSubgroup (m → R)}
    (hX : Stable K X) (hV : Stable K V)
    (T : (n → R) →+ (m → R)) (ht : Respects K T)
    (hr : ∀ x ∈ X, T x ∈ V → x ∈ U) :
    ∃ p : (m → R) →+ (n → R), Respects K p ∧ (∀ y, p y ∈ X) ∧
      (∀ y ∈ V, p y = 0) ∧ ∀ x ∈ X, p (T x) - x ∈ U := by
  let _ := DivisionRing.ofIsUnitOrEqZero hk
  let _ : Module (↥K)ᵐᵒᵖ R := Module.compHom R (RingHom.op K.subtype)
  let X' : Submodule (↥K)ᵐᵒᵖ (n → R) :=
    { X with smul_mem' := fun a _ hx => hX _ hx _ a.unop.prop }
  let V' : Submodule (↥K)ᵐᵒᵖ (m → R) :=
    { V with smul_mem' := fun a _ hy => hV _ hy _ a.unop.prop }
  let L : (n → R) →ₗ[(↥K)ᵐᵒᵖ] (m → R) :=
    { T with map_smul' := fun a x => ht x _ a.unop.prop }
  let F := V'.mkQ.comp (L.comp X'.subtype)
  obtain ⟨g, hg⟩ := generalized_inverse F
  let p := X'.subtype.comp (g.comp V'.mkQ)
  refine ⟨p.toAddMonoidHom, ?_, ?_, ?_, ?_⟩
  · intro y a ha
    exact map_smul p (MulOpposite.op (⟨a, ha⟩ : K)) y
  · exact fun y => (g (V'.mkQ y)).prop
  · intro y hy
    have hz : V'.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
    change X'.subtype (g (V'.mkQ y)) = 0
    rw [hz, map_zero, map_zero]
  · intro x hx
    apply hr _ (X.sub_mem (g (V'.mkQ (T x))).prop hx)
    rw [map_sub]
    exact (Submodule.Quotient.eq V').mp (hg ⟨x, hx⟩)

end FreeCenter.Amalgam
