module

public import FreeCenter.Density.Products

/-! The two commutator calculations at lines 1318–1319 of
`lem:four`, with entries multiplied in the indicated order. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Plane

variable {F : Type*} [DivisionRing F]


open scoped commutatorElement

theorem companion_unit {g : GL₂ F} {p q : F} (he : g.val = !![0,p;1,q]) :
    p ≠ 0 := by
  have hn := row_ne g 0 (by rw [he]; rfl)
  rw [he] at hn
  exact hn

theorem first_comm {g : GL₂ F} {p : Fˣ} {q : F} (hg : g.val = !![0,↑p;1,q]) (e : Fˣ) :
    ∃ c : F, ⁅g,diag 1 e⁆ = diag (MulAut.conj p e) e⁻¹ * low c := by
  let d : F := (q*e - q) * ↑p⁻¹
  refine ⟨(↑(e⁻¹)⁻¹ : F)*d,?_⟩
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,Units.val_mul,triangular',diag_val,hg]
  simp only [Matrix.mul_fin_two,MulAut.conj_apply,Units.val_mul,zero_mul,mul_zero,zero_add,
    add_zero,Units.val_one,mul_one,one_mul,Units.inv_mul,Units.inv_mul_cancel_right,
    d,sub_add_cancel]

theorem second_comm (a d : Fˣ) (c b : F) :
    ⁅diag a d * low c,low b⁆ = low (d*b*↑a⁻¹ - b) := by
  rw [commutatorElement_def,← MulAut.conj_apply,map_mul,MulAut.mul_apply]
  have hc : MulAut.conj (low c) (low b) = low b := by
    rw [MulAut.conj_apply,low_inv,low_mul,low_mul,add_comm c,add_neg_cancel_right]
  rw [hc,diag_low,low_inv,low_mul,sub_eq_add_neg]

theorem double_comm {g : GL₂ F} {p : Fˣ} {q : F}
    (hg : g.val = !![0,↑p;1,q]) (e : Fˣ) (b : F) :
    ⁅⁅g,diag 1 e⁆,low b⁆ =
      low ((↑e⁻¹ : F)*b*(MulAut.conj p e⁻¹ : Fˣ) - b) := by
  obtain ⟨c,hc⟩ := first_comm hg e
  rw [hc,second_comm,map_inv]

end Plane
end
end FreeCenter
