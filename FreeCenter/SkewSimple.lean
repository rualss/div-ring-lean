module

public import Mathlib.Algebra.SkewMonoidAlgebra.Support
public import Mathlib.RingTheory.SimpleRing.Basic

/-! Simplicity of skew group rings (`lem:simple`, §4). -/

@[expose] public section

namespace FreeCenter

open SkewMonoidAlgebra

variable {A Γ : Type*} [DivisionRing A] [Group Γ] [MulSemiringAction Γ A]

/-- Every nonidentity element acts by an outer automorphism, in the precise
sense used in `lem:simple`. There is no nonzero inner implementer. -/
def OuterAction (Γ A : Type*) [Group Γ] [DivisionRing A] [MulSemiringAction Γ A] : Prop :=
  ∀ g : Γ, g ≠ 1 → ¬ ∃ u : A, u ≠ 0 ∧ ∀ a : A, g • a = u * a * u⁻¹

/-- Move a nonzero coefficient to the identity and normalize it, without
increasing the support. Left multiplication also twists that coefficient. -/
private theorem minimal_normalized (I : TwoSidedIdeal (SkewMonoidAlgebra A Γ)) (hi : I ≠ ⊥) :
    ∃ f ∈ I, f.coeff 1 = 1 ∧ ∀ q ∈ I, q ≠ 0 → f.support.card ≤ q.support.card := by
  classical
  have hex : ∃ n : ℕ, ∃ p ∈ I, p ≠ 0 ∧ p.support.card = n := by
    obtain ⟨p, hp, hn : p ≠ 0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hi : ⊥ < I)
    exact ⟨_, p, hp, hn, rfl⟩
  obtain ⟨p, hp, hn, he⟩ := Nat.find_spec hex
  obtain ⟨g, hg⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hn)
  have hc : g⁻¹ • p.coeff g ≠ 0 := by
    intro hz
    apply mem_support_iff.mp hg
    simpa using congrArg (g • ·) hz
  let b := (g⁻¹ • p.coeff g)⁻¹
  refine ⟨single g⁻¹ b * p, I.mul_mem_left _ _ hp, ?_, ?_⟩
  · rw [coeff_single_mul, inv_inv, mul_one]
    exact inv_mul_cancel₀ hc
  · intro q hq hne
    refine (Finset.card_le_card (support_single_mul_subset p b g⁻¹)).trans
      (Finset.card_image_le.trans ?_)
    rw [he]
    exact Nat.find_min' hex ⟨q, hq, hne, rfl⟩

/-- For an outer action the centralizer of the coefficient division ring in
the skew group ring has no terms outside the identity (`lem:simple`). -/
theorem skew_scalar_centralizer (ho : OuterAction Γ A) (f : SkewMonoidAlgebra A Γ)
    (hf : ∀ a : A, f * single 1 a = single 1 a * f) : f = single 1 (f.coeff 1) := by
  classical
  apply SkewMonoidAlgebra.ext
  intro g
  by_cases hg : g = 1
  · simp [hg]
  rw [coeff_single_apply, ite_eq_right hg]
  by_contra hn
  apply ho g hg
  refine ⟨(f.coeff g)⁻¹, inv_ne_zero hn, fun a => ?_⟩
  have he := congrArg (fun p : SkewMonoidAlgebra A Γ => p.coeff g) (hf a)
  change (f * single 1 a).coeff g = (single 1 a * f).coeff g at he
  rw [coeff_mul_single_one, coeff_single_one_mul] at he
  rw [inv_inv, mul_assoc, ← he, inv_mul_cancel_left₀ hn]

/-- `lem:simple` (501–504). The acting group need not be abelian and the
coefficient division ring need not be commutative. -/
theorem skew_simple (ho : OuterAction Γ A) : IsSimpleRing (SkewMonoidAlgebra A Γ) := by
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hi
  obtain ⟨f, hf, he, hmin⟩ := minimal_normalized I hi
  have hcomm (a : A) : f * single 1 a = single 1 a * f := by
    let q := f * single 1 a - single 1 a * f
    have hq : q ∈ I := I.sub_mem (I.mul_mem_right _ _ hf) (I.mul_mem_left _ _ hf)
    have hcoeff (g : Γ) : q.coeff g = f.coeff g * g • a - a * f.coeff g := by
      rw [show q = _ - _ from rfl, coeff_sub, sub_apply, coeff_mul_single_one,
        coeff_single_one_mul]
    have hs : q.support ⊆ f.support := by
      intro g hg
      rw [mem_support_iff] at hg ⊢
      intro h
      exact hg (by rw [hcoeff, h, zero_mul, mul_zero, sub_zero])
    have hlt : q.support ⊂ f.support := by
      rw [Finset.ssubset_iff_of_subset hs]
      exact ⟨1, mem_support_iff.mpr (by rw [he]; exact one_ne_zero),
        notMem_support_iff.mpr (by rw [hcoeff, he, one_smul, one_mul, mul_one, sub_self])⟩
    apply sub_eq_zero.mp
    by_contra hn
    exact (hmin q hq hn).not_gt (Finset.card_lt_card hlt)
  rw [skew_scalar_centralizer ho f hcomm, he, single_one_one] at hf
  exact hf

/-- The injectivity consequence needed in the proof of `lem:coeff`. -/
theorem skew_injective (ho : OuterAction Γ A) {R : Type*} [Ring R] [Nontrivial R]
    (f : SkewMonoidAlgebra A Γ →+* R) : Function.Injective f := by
  have := skew_simple ho
  exact f.injective

end FreeCenter
