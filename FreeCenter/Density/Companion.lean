module

public import FreeCenter.Density.Kernel

/-! A cyclic basis for every noncentral two-by-two matrix over a
division ring. See `lem:four` and Step 1 in `thm:dense`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Plane

variable {F : Type*} [DivisionRing F]


def sim (u : GL₂ F) : Mat F ≃+* Mat F where
  toFun x := u.val * x * (u⁻¹).val
  invFun x := (u⁻¹).val * x * u.val
  left_inv x := by simp only [← mul_assoc, Units.inv_mul, one_mul, Units.inv_mul_cancel_right]
  right_inv x := by simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
  map_mul' x y := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_add' x y := by rw [mul_add,add_mul]

theorem sim_apply (u : GL₂ F) (x : Mat F) : sim u x = u.val * x * (u⁻¹).val := rfl
@[simp] theorem sim_unit (u v : GL₂ F) : sim u v.val = (MulAut.conj u v).val := rfl
theorem sim_mul (u v : GL₂ F) (x : Mat F) : sim (u*v) x = sim u (sim v x) := by
  simp only [sim_apply,mul_inv_rev,Units.val_mul,mul_assoc]
@[simp] theorem sim_one (x : Mat F) : sim 1 x = x := by simp [sim_apply]
@[simp] theorem sim_cancel (u : GL₂ F) (x : Mat F) : sim u⁻¹ (sim u x) = x := by
  rw [← sim_mul,inv_mul_cancel,sim_one]

def Scalar (A : Mat F) : Prop := ∀ B, A * B = B * A

theorem scalar_diag {a : F} (h : ∀ b, b*a = a*b) : Scalar !![a,0;0,a] := by
  intro B
  rw [Matrix.eta_fin_two B]
  simp [h]

theorem scalar_of_preserves {A : Mat F} (h : ∀ u, sim u A 1 0 = 0) : Scalar A := by
  have hc : A 1 0 = 0 := by simpa using h 1
  have hb : A 0 1 = 0 := by
    have hh := h swap
    rw [sim_apply,swap_inv,Matrix.mul_apply,Fin.sum_univ_two,(swap_apply ..).2,(swap_apply ..).2] at hh
    simpa [swap_val] using hh
  have ha (x : F) : x * A 0 0 = A 1 1 * x := by
    have hh := h (low x)
    rw [sim_apply,low_inv,Matrix.mul_apply,Fin.sum_univ_two,(low_apply ..).2,(low_apply ..).2] at hh
    simp [low_val,hc,hb] at hh
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hh)
  have he : A 0 0 = A 1 1 := by simpa using ha 1
  rw [Matrix.eta_fin_two A,hc,hb,← he]
  exact scalar_diag (fun b => by rw [ha b,he])

theorem central_shape {A : Mat F} (h : Scalar A) :
    ∃ a : F, A = !![a,0;0,a] ∧ ∀ x, x*a = a*x := by
  have he (x : F) := h (low x).val
  have ha (x : F) : A 1 1*x = x*A 0 0 := by
    have := congrArg (fun m : Mat F => m 1 0) (he x)
    simp [low_val,Matrix.mul_apply,Fin.sum_univ_two] at this
    exact add_left_cancel (this.trans (add_comm _ _))
  have hb : A 0 1 = 0 := by
    have := congrArg (fun m : Mat F => m 0 0) (he 1)
    simpa [low_val,Matrix.mul_apply,Fin.sum_univ_two] using this
  have hc : A 1 0 = 0 := by
    have := congrArg (fun m : Mat F => m 1 1) (h (up 1).val)
    simpa [up_val,Matrix.mul_apply,Fin.sum_univ_two] using this
  have hd : A 1 1 = A 0 0 := by simpa using ha 1
  exact ⟨A 0 0,(Matrix.eta_fin_two A).trans (by rw [hb,hc,hd]),
    fun x => (ha x).symm.trans (by rw [hd])⟩

theorem cyclic_basis {A : Mat F} (hc : A 1 0 ≠ 0) :
    ∃ (u : GL₂ F) (p q : F), sim u A = !![0,p;1,q] := by
  let v := diag 1 (Units.mk0 _ hc) * up (A 0 0)
  have hv : v.val = !![1,A 0 0;0,A 1 0] := by simp [v,diag_val,up_val]
  have he (i) : (A*v.val) i 0 = v.val i 1 := by
    rw [hv]
    fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  have hf (i) : sim v⁻¹ A i 0 = (1 : Mat F) i 1 := by
    rw [sim_apply,inv_inv,mul_assoc]
    have h : ((v⁻¹).val * (A*v.val)) i 0 = ((v⁻¹).val * v.val) i 1 := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      simp only [he]
    rw [h,Units.inv_mul]
  let B := sim v⁻¹ A
  refine ⟨v⁻¹,B 0 1,B 1 1,?_⟩
  exact (Matrix.eta_fin_two _).trans (by rw [hf 0,hf 1]; simp [B])

theorem companion {A : Mat F} (h : ¬Scalar A) :
    ∃ (u : GL₂ F) (p q : F), sim u A = !![0,p;1,q] := by
  obtain ⟨u,hu⟩ := not_forall.mp (mt scalar_of_preserves h)
  obtain ⟨v,p,q,he⟩ := cyclic_basis hu
  exact ⟨v*u,p,q,(sim_mul _ _ _).trans he⟩

end Plane
end
end FreeCenter
