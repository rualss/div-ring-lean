module

public import FreeCenter.Density.Lift

/-! Whitehead's identity and reduction to a diagonal entry of
order zero in `lem:density`(c). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Plane

variable {F : Type*} [DivisionRing F]


open scoped commutatorElement

def turn (a : Fˣ) := up (a : F) * low (-(↑a⁻¹ : F)) * up (a : F)

theorem turn_val (a : Fˣ) :
    (turn a).val = !![0,(a : F);-↑a⁻¹,0] := by
  simp [turn,low_val,up_val]

theorem whitehead (a : Fˣ) : turn a * turn (-1) = diag a a⁻¹ :=
  Units.ext (by simp [turn_val,diag_val])

theorem turn_swap : turn (1 : Fˣ) * diag (-1) 1 = swap :=
  Units.ext (by simp [turn_val,diag_val,swap_val])

theorem diagonal_commutator (a b : Fˣ) :
    diag a a⁻¹ * diag b b⁻¹ * diag (b*a)⁻¹ (b*a) = diag ⁅a,b⁆ 1 := by
  rw [diag_mul,diag_mul,mul_inv_rev,commutatorElement_def]
  simp [mul_assoc]

theorem comm_low (e : Fˣ) (z : F) :
    ⁅diag 1 e,low z⁆ = low (((e : F)-1)*z) := by
  rw [commutatorElement_def,← MulAut.conj_apply,diag_low,low_inv,low_mul]
  rw [sub_mul,one_mul,sub_eq_add_neg]
  simp

theorem comm_up (e : Fˣ) (z : F) :
    ⁅diag e 1,up z⁆ = up (((e : F)-1)*z) := by
  rw [commutatorElement_def,← MulAut.conj_apply,diag_up,up_inv,up_mul]
  rw [sub_mul,one_mul,sub_eq_add_neg]
  simp

end Plane

namespace Twins
variable {k : Type v} [Field k] (T : Twins.{u} k)

open Plane Series

def elementary : Set T.MatUnits := Set.range low ∪ Set.range up

theorem swap_decompose (h : T.Rich) (P : Subgroup T.MatUnits)
    (hp : T.elementary ⊆ P) :
    (∀ a b, weight (diag a b : T.MatUnits) = 0 → diag a b ∈ P) ∧ (swap : T.MatUnits) ∈ P := by
  have ht (x : T.Seriesˣ) : turn x ∈ P := mul_mem
    (mul_mem (hp (Or.inr ⟨_,rfl⟩)) (hp (Or.inl ⟨_,rfl⟩))) (hp (Or.inr ⟨_,rfl⟩))
  have hd (a : T.Seriesˣ) : diag a a⁻¹ ∈ P := by
    rw [← whitehead]
    exact mul_mem (ht _) (ht _)
  have he (a : T.Seriesˣ) (ha : ord (a : T.Series) = 0) : diag a 1 ∈ P := by
    obtain ⟨b,hb⟩ := order_zero_commutator T h.diff a ha
    rw [← hb,← diagonal_commutator]
    exact mul_mem (mul_mem (hd _) (hd _)) (by simpa using hd (b*Series.t T)⁻¹)
  constructor
  · intro a b hab
    rw [weight_diag] at hab
    have hab' : ord ((a*b : T.Seriesˣ) : T.Series) = 0 := (ord_mul a.ne_zero b.ne_zero).trans hab
    have hh := mul_mem (he _ hab') (hd b⁻¹)
    simpa only [diag_mul,mul_inv_cancel_right,inv_inv,one_mul] using hh
  · rw [← turn_swap]
    exact mul_mem (ht _) (he _ (by rw [Units.val_neg,Units.val_one,ord_neg,ord_one]))

theorem generated_by_elementary (h : T.Rich) {P : Subgroup T.MatUnits}
    (hp : T.elementary ⊆ P) : T.H ≤ P := by
  obtain ⟨di,sw⟩ := T.swap_decompose h P hp
  have hpiv (g : T.MatUnits) (ha : g.val 0 0 ≠ 0) (hg : weight g = 0) : g ∈ P := by
    rw [weight_pivot ha] at hg
    refine (factor_unit g ha) ▸ mul_mem
      (mul_mem (hp (Or.inl ⟨_,rfl⟩)) (di _ _ ?_)) (hp (Or.inr ⟨_,rfl⟩))
    rw [weight_diag]
    exact hg
  intro g hg
  by_cases ha : g.val 0 0 = 0
  · have hs : (swap*g).val 0 0 ≠ 0 := by
      rw [Units.val_mul,(swap_apply ..).1]
      exact col_ne g _ ha
    have hm := hpiv (swap*g) hs ((weight_swap_mul g).trans ((T.mem_H _).mp hg))
    simpa only [← mul_assoc,swap_mul_swap,one_mul] using mul_mem sw hm
  exact hpiv g ha hg

theorem elementary_le : T.elementary ⊆ T.H := by
  rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩)
  · exact T.weight_low x
  exact T.weight_up x

theorem H_generated (h : T.Rich) : Subgroup.closure T.elementary = T.H :=
  le_antisymm ((Subgroup.closure_le _).mpr T.elementary_le)
    (T.generated_by_elementary h Subgroup.subset_closure)

end Twins
end
end FreeCenter
