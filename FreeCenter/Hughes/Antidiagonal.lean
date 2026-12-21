module

public import Mathlib.RingTheory.HahnSeries.Addition
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finset.SMulAntidiagonal
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Algebra.Order.Group.Defs

/-! Antidiagonals for noncommutative ordered exponents. Used to
construct the series division ring for `rem:L537`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


namespace MN

open scoped Pointwise

variable {G A : Type*} [Group G] [LinearOrder G] [MulLeftStrictMono G]
  [MulRightStrictMono G] [DivisionRing A] [MulSemiringAction G A]

theorem ordered : IsOrderedCancelSMul G G where
  smul_le_smul_left _ _ h g := (h.eq_or_lt.elim (fun he => (congrArg (g * ·) he).le)
    fun hh => (mul_lt_mul_right hh g).le)
  smul_le_smul_right _ _ h g := (h.eq_or_lt.elim (fun he => (congrArg (· * g) he).le)
    fun hh => (mul_lt_mul_left hh g).le)
  le_of_smul_le_smul_left a _ _ h := le_of_not_gt fun hh => (mul_lt_mul_right hh a).not_ge h
  le_of_smul_le_smul_right _ _ c h := le_of_not_gt fun hh => (mul_lt_mul_left hh c).not_ge h

attribute [local instance] ordered

/-- At each coordinate the possible left exponents form a finite set. -/
theorem finite_at {S T : Set G} (hs : S.IsPWO) (ht : T.IsPWO) (z : G) :
    {g | g ∈ S ∧ g⁻¹*z ∈ T}.Finite := by
  apply ((Set.SMulAntidiagonal.finite_of_isPWO hs ht z).image Prod.fst).subset
  rintro g ⟨hg,hg'⟩
  exact ⟨(g,g⁻¹*z),⟨hg,hg',mul_inv_cancel_left g z⟩,rfl⟩

theorem finite_term (X Y : HahnSeries G A) (z : G) :
    Function.HasFiniteSupport (fun g => X.coeff g * g • Y.coeff (g⁻¹*z)) := by
  apply (finite_at X.isPWO_support Y.isPWO_support z).subset
  intro g h
  change X.coeff g * g • Y.coeff (g⁻¹*z) ≠ 0 at h
  exact ⟨fun he => h (by rw [he,zero_mul]),fun he => h (by rw [he,smul_zero,mul_zero])⟩

omit [MulLeftStrictMono G] [MulRightStrictMono G] in
theorem support_star (X Y : HahnSeries G A) :
    Function.support (fun z => ∑ᶠ g, X.coeff g * g • Y.coeff (g⁻¹*z)) ⊆ X.support • Y.support := by
  intro z h
  by_contra hn
  apply h
  apply finsum_eq_zero_of_forall_eq_zero
  intro a
  by_cases ha : X.coeff a = 0
  · rw [ha,zero_mul]
  have hb : Y.coeff (a⁻¹*z) = 0 := by
    by_contra hn'
    exact hn ⟨a,ha,a⁻¹*z,hn',mul_inv_cancel_left a z⟩
  rw [hb,smul_zero,mul_zero]

theorem summable_star (X Y : HahnSeries G A) :
    (Function.support (fun z => ∑ᶠ g, X.coeff g * g • Y.coeff (g⁻¹*z))).IsPWO :=
  (X.isPWO_support.smul Y.isPWO_support).mono (support_star X Y)

omit [Group G] [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]
  [MulSemiringAction G A] in
theorem rectangle (f : G → G → A) {S T : Set G} (hs : S.Finite) (ht : T.Finite)
    (h : ∀ i j, f i j ≠ 0 → i ∈ S ∧ j ∈ T) :
    ∑ᶠ i, ∑ᶠ j, f i j = ∑ i ∈ hs.toFinset, ∑ j ∈ ht.toFinset, f i j := by
  rw [finsum_eq_sum_of_support_subset _ (s := hs.toFinset)]
  · refine Finset.sum_congr rfl fun i _ => finsum_eq_sum_of_support_subset _ ?_
    intro j hj
    exact ht.mem_toFinset.mpr (h i j hj).2
  intro i hi
  apply hs.mem_toFinset.mpr
  by_contra hn
  apply hi
  exact finsum_eq_zero_of_forall_eq_zero fun j => by
    by_contra he
    exact hn (h i j he).1

theorem triple (X Y Z : HahnSeries G A) (z : G) :
    let f := fun t g : G => X.coeff g * g • Y.coeff (g⁻¹*t) * t • Z.coeff (t⁻¹*z)
    ∑ᶠ t, ∑ᶠ g, f t g = ∑ᶠ g, ∑ᶠ t, f t g := by
  intro f
  have hs := finite_at (X.isPWO_support.smul Y.isPWO_support) Z.isPWO_support z
  have ht := finite_at X.isPWO_support (Y.isPWO_support.smul Z.isPWO_support) z
  have hh (t g : G) (hn : f t g ≠ 0) :
      (t ∈ X.support • Y.support ∧ t⁻¹*z ∈ Z.support) ∧
      (g ∈ X.support ∧ g⁻¹*z ∈ Y.support • Z.support) := by
    have hg : X.coeff g ≠ 0 := fun h => hn (by simp [f,h])
    have ha : Y.coeff (g⁻¹*t) ≠ 0 := fun h => hn (by simp [f,h])
    have hb : Z.coeff (t⁻¹*z) ≠ 0 := fun h => hn (by simp [f,h])
    exact ⟨⟨⟨g,hg,g⁻¹*t,ha,mul_inv_cancel_left g t⟩,hb⟩,
      hg,g⁻¹*t,ha,t⁻¹*z,hb,by change g⁻¹*t*(t⁻¹*z) = g⁻¹*z; rw [mul_assoc,mul_inv_cancel_left]⟩
  rw [rectangle f hs ht hh,rectangle (fun g t => f t g) ht hs (fun g t h => (hh t g h).symm)]
  exact Finset.sum_comm

end MN
end Hughes
end
end FreeCenter
