module

public import FreeCenter.Density.Companion

/-! Transvections on a two-dimensional skew vector space, in the
sense of `lem:density`, `lem:four` and `thm:dense`. In dimension two,
a nonzero square-zero increment has rank one. We allow zero increment
as well and prove the exact conjugate normal form. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Plane

variable {F : Type*} [DivisionRing F]


def Transvection (g : GL₂ F) := (g.val - 1)^2 = 0

theorem scalar_nil {A : Mat F} (hs : Scalar A) (hn : A^2 = 0) : A = 0 := by
  obtain ⟨a,rfl,_⟩ := central_shape hs
  have he := congrArg (fun B : Mat F => B 0 0) hn
  simp [sq] at he
  subst a
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem Transvection.low (x : F) : Transvection (Plane.low x) := by
  rw [Transvection,low_val,Matrix.one_fin_two,sq]
  simp
  ext i j
  fin_cases i <;> rfl

theorem Transvection.conj {g : GL₂ F} (h : Transvection g) (u : GL₂ F) :
    Transvection (MulAut.conj u g) := by
  rw [Transvection,← sim_unit,← map_one (sim u),← map_sub,← map_pow,h,map_zero]

theorem Transvection.up (x : F) : Transvection (Plane.up x) := by
  rw [← swap_low]
  simpa only [MulAut.conj_apply,swap_inv] using (Transvection.low x).conj swap

theorem Transvection.normal {g : GL₂ F} (h : Transvection g) :
    ∃ (u : GL₂ F) (b : F), MulAut.conj u g = Plane.low b := by
  by_cases hs : Scalar (g.val-1)
  · have hg : g = 1 := Units.ext (sub_eq_zero.mp (scalar_nil hs h))
    exact ⟨1,0,by simp [hg]⟩
  obtain ⟨u,p,q,hu⟩ := companion hs
  have hz : (!![(0:F),p;1,q] : Mat F)^2 = 0 := by
    rw [← hu,← map_pow,h,map_zero]
  have hp := congrArg (fun A : Mat F => A 0 0) hz
  have hq := congrArg (fun A : Mat F => A 1 0) hz
  simp [sq] at hp hq
  subst p q
  refine ⟨u,1,Units.ext ?_⟩
  rw [map_sub,map_one,sim_unit,sub_eq_iff_eq_add] at hu
  rw [hu,low_val,Matrix.one_fin_two]
  simp

theorem transvection_iff (g : GL₂ F) : Transvection g ↔
    ∃ (u : GL₂ F) (b : F), MulAut.conj u (low b) = g := by
  constructor
  · intro h
    obtain ⟨u,b,he⟩ := h.normal
    exact ⟨u⁻¹,b,by rw [← he,← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply]⟩
  · rintro ⟨u,b,rfl⟩
    exact (Transvection.low b).conj _

end Plane

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)

open Series Plane

theorem transvection_mem {g : T.MatUnits} (hg : Transvection g) : g ∈ T.H := by
  obtain ⟨u,b,rfl⟩ := (transvection_iff _).mp hg
  rw [mem_H,weight_conj,weight_low]

theorem all_transvections (h : T.Rich) :
    Subgroup.closure {g : T.MatUnits | Transvection g} = T.H := by
  apply le_antisymm ((Subgroup.closure_le _).mpr (fun _ hg => T.transvection_mem hg))
  apply T.generated_by_elementary h
  rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩)
  · exact Subgroup.subset_closure (Transvection.low x)
  exact Subgroup.subset_closure (Transvection.up x)

/-- Correct the weight by scaling just the second row. -/
theorem transvection_basis {g : T.MatUnits} (hg : Transvection g) :
    ∃ u ∈ T.H, ∃ b, MulAut.conj u g = low b := by
  obtain ⟨v,z,he⟩ := hg.normal
  let a := Series.t T ^ (-weight v)
  refine ⟨diag 1 a * v,?_,_,by rw [map_mul,MulAut.mul_apply,he,diag_low]⟩
  rw [mem_H,weight_mul,weight_diag,Units.val_one,ord_one,zero_add]
  unfold a
  rw [Units.val_zpow_eq_zpow_val,ord_pow_t,neg_add_cancel]

end Twins
end
end FreeCenter
