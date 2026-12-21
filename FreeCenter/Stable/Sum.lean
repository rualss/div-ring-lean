module

public import FreeCenter.Stable.Equivalence

/-! Sums of two units in `thm:ring`(b). Compute the degree of
t^q−1 with the two diagonal orders from §8. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Series Plane

theorem order_power_sub (n : ℕ) (hn : 0 < n) :
    (Series.t T : T.Series)^n - 1 ≠ 0 ∧ ord ((Series.t T : T.Series)^n - 1) = 0 := by
  have he : ord (-(1:T.Series)) = 0 := (ord_neg ..).trans (ord_one T)
  have h : AtLeast (ord (-(1:T.Series))+1) ((Series.t T : T.Series)^n - 1 - -1) := by
    rw [he,zero_add,sub_neg_eq_add,sub_add_cancel,← zpow_natCast,Series.power]
    exact (single_bound T n 1).mono (by omega)
  simpa only [he] using Series.agree (neg_ne_zero.mpr one_ne_zero) h

theorem order_power_inverse_sub (n : ℕ) (hn : 0 < n) :
    ord (((Series.t T : T.Series)^n)⁻¹ - 1) = -(n : ℤ) := by
  let a := (Series.t T : T.Series)^n
  have ha : a ≠ 0 := pow_ne_zero n (Series.t T).ne_zero
  have he : a⁻¹ - 1 = -((a-1)*a⁻¹) := by
    rw [sub_mul,mul_inv_cancel₀ ha,one_mul,neg_sub]
  rw [he,ord_neg,ord_mul (T.order_power_sub n hn).1 (inv_ne_zero ha),
    (T.order_power_sub n hn).2,ord_inv ha,zero_add]
  unfold a
  rw [← zpow_natCast,ord_pow_t]

theorem power_matrix (n : ℕ) :
    T.matrix (T.ofR ((T.t : T.R)^n - 1)) =
      !![(Series.t T : T.Series)^n-1,0;0,((Series.t T : T.Series)^n)⁻¹-1] := by
  have hh : T.ofR ((T.t : T.R)^n - 1) = ((T.tQ^n - 1 : T.Q) : T.D) := by
    change _ = T.Q.subtype (T.tQ^n - 1)
    rw [map_sub,map_pow,map_one,map_sub,map_pow,map_one]
    rfl
  rw [hh,matrix_Q]
  simp [τQ_t,embed_t,inv_pow]

theorem power_sub (h : T.Rich) (n : ℕ) (hn : 0 < n) :
    (T.t : T.R)^n - 1 ≠ 0 ∧ T.alt.degree ((T.t : T.R)^n - 1) = n := by
  let f := (T.t : T.R)^n - 1
  have he : T.matrix (T.ofR f) 0 0 ≠ 0 := by
    unfold f
    rw [power_matrix]
    exact (T.order_power_sub n hn).1
  have hd : T.ofR f ≠ 0 := fun h => he (by rw [h,map_zero]; rfl)
  let d := Units.mk0 _ hd
  refine ⟨fun hz => hd (by unfold f; rw [hz,map_zero]),?_⟩
  have hw : weight (T.matrixUnits d) = -(n : ℤ) := by
    rw [weight_pivot (g := T.matrixUnits d) he]
    change ord (T.matrix (T.ofR ((T.t : T.R)^n - 1)) 0 0) + ord (schur (T.matrix (T.ofR ((T.t : T.R)^n - 1)))) = _
    rw [T.power_matrix,schur_triangle (by rfl)]
    exact (congrArg₂ (· + ·) (T.order_power_sub n hn).2
      (T.order_power_inverse_sub n hn)).trans (zero_add _)
  have hh : degree T.χ d = T.alt.degree f := T.degree_R rfl
  rw [← T.weight_mapped] at hw
  change degree T.indexChar (T.matrixUnits d) = _ at hw
  rw [T.character h,hh,neg_inj] at hw
  exact Int.ofNat_injective hw

theorem sum_units (h : T.Rich) (ht : T.UnitTransitive) (f : T.R) :
    ∃ a b : T.Rˣ, (a : T.R) + b = f := by
  by_cases hz : f = 0
  · exact ⟨1,-1,by simp [hz]⟩
  by_cases hd : T.alt.degree f = 0
  · have hf := (T.alt.unit_iff hz).mpr hd
    have hc : (1 : T.E) - T.c ≠ 0 := sub_ne_zero.mpr (fun e =>
      transcendental_not_scalar h.trans (e ▸ one_mem _))
    let a := T.j T.c
    let b := T.j (Units.mk0 _ hc)
    have he : (a : T.R) + b = 1 := by
      change T.i _ + T.i (1-T.c) = _
      rw [← map_add,add_sub_cancel,map_one]
    exact ⟨a*hf.unit,b*hf.unit,by rw [Units.val_mul,Units.val_mul,← add_mul,he,one_mul]; rfl⟩
  obtain ⟨hg,he⟩ := T.power_sub h _ (Nat.pos_of_ne_zero hd)
  obtain ⟨u,v,hh⟩ := T.equivalent h ht hz hg he.symm
  refine ⟨v*T.t^(T.alt.degree f)*u⁻¹,(-v)*u⁻¹,?_⟩
  rw [Units.val_mul,Units.val_mul _ u⁻¹,← add_mul,Units.val_mul,Units.val_pow_eq_pow_val,
    Units.val_neg,← sub_eq_add_neg,← mul_sub_one,← hh,Units.mul_inv_cancel_right]

end Twins
end
end FreeCenter
