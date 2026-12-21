module

public import FreeCenter.Density.Pivots
public import FreeCenter.Density.Open

/-! The integer character in `lem:density`(b) via the two pivot
orders. The swap computation is valid in a skew series field. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Series Plane Filter Topology

namespace Series

theorem ord_neg (x : T.Series) : ord (-x) = ord x := by
  by_cases hx : x = 0
  · rw [hx,neg_zero]
  exact (ord_bound x).neg.eq_ord (by rw [coeff_neg]; exact neg_ne_zero.mpr (leading_ne hx))

end Series

variable {T}

open Classical in
def weight (g : T.MatUnits) : ℤ :=
  if g.val 0 0 = 0 then ord (g.val 1 0) + ord (g.val 0 1)
  else ord (g.val 0 0) + ord (schur g.val)

theorem weight_pivot {g : T.MatUnits} (h : g.val 0 0 ≠ 0) :
    weight g = ord (g.val 0 0) + ord (schur g.val) := ite_eq_right h

theorem weight_zero {g : T.MatUnits} (h : g.val 0 0 = 0) :
    weight g = ord (g.val 1 0) + ord (g.val 0 1) := ite_eq_left h

theorem weight_low_mul (x : T.Series) (g : T.MatUnits) :
    weight (low x * g) = weight g := by
  by_cases h : g.val 0 0 = 0
  · rw [weight_zero (g := low x * g) (by rw [Units.val_mul,(low_apply ..).1,h]),weight_zero h,
      Units.val_mul,(low_apply ..).2,(low_apply ..).1,h,mul_zero,zero_add]
  rw [weight_pivot (g := low x * g) (by rwa [Units.val_mul,(low_apply ..).1]),
    weight_pivot h,Units.val_mul,(low_apply ..).1,schur_low h]

theorem weight_diag_mul (x y : T.Seriesˣ) (g : T.MatUnits) :
    weight (diag x y * g) = (ord x.val + ord y.val) + weight g := by
  by_cases h : g.val 0 0 = 0
  · rw [weight_zero (g := diag x y * g) (by rw [Units.val_mul,(diag_apply ..).1,h,mul_zero]),
      weight_zero h,Units.val_mul,(diag_apply ..).2,(diag_apply ..).1,
      ord_mul y.ne_zero (col_ne _ _ h),ord_mul x.ne_zero (row_ne _ _ h)]
    omega
  rw [weight_pivot (g := diag x y * g) (by
        rw [Units.val_mul,(diag_apply ..).1]
        exact mul_ne_zero x.ne_zero h),
    weight_pivot h,Units.val_mul,(diag_apply ..).1,schur_diag,ord_mul x.ne_zero h,
    ord_mul y.ne_zero (schur_ne g h)]
  omega

theorem weight_swap_mul (g : T.MatUnits) :
    weight (swap * g) = weight g := by
  by_cases ha : g.val 0 0 = 0
  · rw [weight_zero ha,weight_pivot (g := swap * g) (by
        rw [Units.val_mul,(swap_apply ..).1]; exact col_ne _ _ ha),
      Units.val_mul,(swap_apply ..).1,schur_swap_zero ha]
  by_cases hc : g.val 1 0 = 0
  · rw [weight_pivot ha,weight_zero (g := swap * g) (by
        rw [Units.val_mul,(swap_apply ..).1,hc]),
      Units.val_mul,(swap_apply ..).2,(swap_apply ..).1,schur_triangle hc]
  rw [weight_pivot ha,weight_pivot (g := swap * g) (by rwa [Units.val_mul,(swap_apply ..).1]),
    Units.val_mul,(swap_apply ..).1,schur_swap ha hc,ord_neg,
    ord_mul (mul_ne_zero ha (inv_ne_zero hc)) (schur_ne g ha),
    ord_mul ha (inv_ne_zero hc),ord_inv hc]
  omega

theorem weight_one (T : Twins.{u} k) : weight (1 : T.MatUnits) = 0 := by
  rw [weight_pivot (by simp),Units.val_one,schur_one]
  simp [ord_one]

theorem weight_mul (a b : T.MatUnits) : weight (a*b) = weight a + weight b := by
  revert b
  induction a using Plane.induction with
  | low_case x =>
    intro b
    rw [weight_low_mul,← mul_one (low x),weight_low_mul,weight_one,zero_add]
  | diag_case x y =>
    intro b
    rw [weight_diag_mul,← mul_one (diag x y),weight_diag_mul,weight_one,add_zero]
  | swap_case =>
    intro b
    rw [weight_swap_mul,← mul_one (swap : T.MatUnits),weight_swap_mul,weight_one,zero_add]
  | mul_case a b ha hb =>
    intro c
    rw [ha b,mul_assoc,ha,hb,add_assoc]

variable (T)

/-- Additive integer values in multiplicative notation. -/
def indexChar : T.MatUnits →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (weight g)
  map_one' := congrArg Multiplicative.ofAdd (weight_one T)
  map_mul' x y := congrArg Multiplicative.ofAdd (weight_mul x y)

abbrev H := T.indexChar.ker

theorem mem_H (g : T.MatUnits) : g ∈ T.H ↔ weight g = 0 := Iff.rfl

theorem weight_diag (x y : T.Seriesˣ) : weight (diag x y) = ord (x : T.Series) + ord (y : T.Series) := by
  rw [← mul_one (diag x y),weight_diag_mul,weight_one,add_zero]

theorem weight_low (x : T.Series) : weight (low x) = 0 := by
  rw [← mul_one (low x),weight_low_mul,weight_one]

theorem weight_swap : weight (swap : T.MatUnits) = 0 := by
  rw [← mul_one (swap : T.MatUnits),weight_swap_mul,weight_one]

theorem weight_up (x : T.Series) : weight (up x) = 0 := by
  rw [← swap_low,weight_mul,weight_swap_mul,weight_low,weight_swap,zero_add]

theorem weight_inv (g : T.MatUnits) : weight g⁻¹ = -weight g := by
  have he := weight_mul g g⁻¹
  rw [mul_inv_cancel,weight_one] at he
  omega

theorem weight_conj (a g : T.MatUnits) : weight (MulAut.conj a g) = weight g := by
  rw [MulAut.conj_apply,weight_mul,weight_mul,weight_inv]
  omega

end Twins
end
end FreeCenter
