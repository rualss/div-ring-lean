module

public import FreeCenter.Density.Plane

/-! Gaussian elimination in dimension two, used for `lem:density`.
The pivot decomposition is also a local chart at the identity. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Plane

variable {F : Type*} [DivisionRing F]


def schur (A : Mat F) := A 1 1 - A 1 0 * (A 0 0)⁻¹ * A 0 1

theorem schur_ne (g : GL₂ F) (h : g.val 0 0 ≠ 0) : schur g.val ≠ 0 := by
  let x := -(g.val 1 0 * (g.val 0 0)⁻¹)
  have he (j) : (low x * g).val 1 j = x * g.val 0 j + g.val 1 j := (low_apply x _ _).2
  have ha : (low x * g).val 1 0 = 0 := by
    rw [he,show x = _ from rfl,neg_mul,inv_mul_cancel_right₀ h,neg_add_cancel]
  have hb := row_ne _ 1 ha
  rw [he,show x = _ from rfl,neg_mul,neg_add_eq_sub] at hb
  exact hb

theorem factor (A : Mat F) (ha : A 0 0 ≠ 0) (hd : schur A ≠ 0) :
    (low (A 1 0 * (A 0 0)⁻¹) * diag (Units.mk0 _ ha) (Units.mk0 _ hd) *
      up ((A 0 0)⁻¹ * A 0 1)).val = A := by
  conv_rhs => rw [Matrix.eta_fin_two A]
  rw [Units.val_mul,Units.val_mul,low_val,diag_val,up_val,Matrix.mul_fin_two,Matrix.mul_fin_two]
  simp [schur,ha,mul_assoc]

theorem factor_unit (g : GL₂ F) (ha : g.val 0 0 ≠ 0) :
    low (g.val 1 0 * (g.val 0 0)⁻¹) *
      diag (Units.mk0 _ ha) (Units.mk0 _ (schur_ne g ha)) *
      up ((g.val 0 0)⁻¹ * g.val 0 1) = g := Units.ext (factor g.val ha _)

/-- No inversion induction step is needed. -/
@[elab_as_elim]
theorem induction {P : GL₂ F → Prop} (g : GL₂ F)
    (low_case : ∀ x, P (low x)) (diag_case : ∀ a b, P (diag a b)) (swap_case : P swap)
    (mul_case : ∀ a b, P a → P b → P (a*b)) : P g := by
  have upper (x) : P (up x) := by
    rw [← swap_low]
    exact mul_case _ _ (mul_case _ _ swap_case (low_case _)) swap_case
  have pivot (A : GL₂ F) (h : A.val 0 0 ≠ 0) : P A :=
    (factor_unit A h) ▸ mul_case _ _ (mul_case _ _ (low_case _) (diag_case ..)) (upper _)
  by_cases h : g.val 0 0 = 0
  · have hs : (swap * g).val 0 0 ≠ 0 := by
      rw [Units.val_mul,(swap_apply ..).1]
      exact col_ne g _ h
    simpa only [← mul_assoc,swap_mul_swap,one_mul] using mul_case _ _ swap_case (pivot _ hs)
  exact pivot _ h

theorem triangular (a d : Fˣ) (b : F) :
    (diag a d * up (↑a⁻¹ * b)).val = !![↑a,b;0,↑d] := by simp [diag_val,up_val]

theorem triangular' (a d : Fˣ) (c : F) :
    (diag a d * low (↑d⁻¹ * c)).val = !![↑a,0;c,↑d] := by simp [diag_val,low_val]

end Plane
end
end FreeCenter
