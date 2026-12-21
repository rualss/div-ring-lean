module

public import FreeCenter.Density.Pivot

/-! Behavior of the second pivot under elementary operations.
See the character calculation of `lem:density`(b). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Plane

variable {F : Type*} [DivisionRing F]


variable {A : Mat F}

theorem schur_low (h : A 0 0 ≠ 0) (x : F) :
    schur ((low x).val * A) = schur A := by
  rw [schur,(low_apply ..).2,(low_apply ..).2,(low_apply ..).1,(low_apply ..).1,
    add_mul,mul_inv_cancel_right₀ h,add_mul,add_sub_add_left_eq_sub]
  rfl

theorem schur_diag (A : Mat F) (x y : Fˣ) :
    schur ((diag x y).val * A) = y * schur A := by
  rw [schur,(diag_apply ..).2,(diag_apply ..).2,(diag_apply ..).1,(diag_apply ..).1,
    mul_inv_rev,schur,mul_sub]
  simp only [mul_assoc,inv_mul_cancel_left₀ x.ne_zero]

theorem schur_swap (ha : A 0 0 ≠ 0) (hc : A 1 0 ≠ 0) :
    schur ((swap : GL₂ F).val * A) = -(A 0 0 * (A 1 0)⁻¹ * schur A) := by
  rw [schur,(swap_apply ..).2,(swap_apply ..).2,(swap_apply ..).1,(swap_apply ..).1,
    schur,mul_sub,neg_sub]
  simp only [← mul_assoc,inv_mul_cancel_right₀ hc,mul_inv_cancel₀ ha,one_mul]

theorem schur_swap_zero (ha : A 0 0 = 0) :
    schur ((swap : GL₂ F).val * A) = A 0 1 := by
  rw [schur,(swap_apply ..).2,(swap_apply ..).2,ha,zero_mul,zero_mul,sub_zero]

theorem schur_triangle (hc : A 1 0 = 0) : schur A = A 1 1 := by
  rw [schur,hc,zero_mul,zero_mul,sub_zero]

theorem schur_one : schur (1 : Mat F) = 1 := by simp [schur]

end Plane
end
end FreeCenter
