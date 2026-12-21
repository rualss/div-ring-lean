module

public import FreeCenter.Density.Codimensions
public import FreeCenter.Density.Transvections
public import FreeCenter.Density.Approximation

/-! The conjugates of any transvection approach the identity as
in `lem:density`, line 1283. Even H-conjugators suffice. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Filter Topology Series Plane

theorem contracts (x : T.MatUnits) (hx : Transvection x) :
    ∃ c : ℤ → T.MatUnits, (∀ n, c n ∈ T.H) ∧
      Tendsto (fun n => MulAut.conj (c n) x) atTop (𝓝 1) := by
  obtain ⟨u,hu,b,hb⟩ := T.transvection_basis hx
  let a := fun n : ℤ => Series.t T ^ n
  let d := fun n => diag (a n)⁻¹ (a n)
  have hd (n) : d n ∈ T.H := by
    rw [mem_H,show d n = diag _ _ from rfl,weight_diag,Units.val_inv_eq_inv_val,
      ord_inv (a n).ne_zero,neg_add_cancel]
  have ha : Tendsto (fun n => (a n : T.Series)) atTop (𝓝 0) := by
    simpa only [a,Units.val_zpow_eq_zpow_val,map_zpow₀,embed_t] using t_small T
  have he (n) : MulAut.conj (d n * u) x =
      low ((a n : T.Series) * b * (a n : T.Series)) := by
    rw [map_mul,MulAut.mul_apply,hb,show d n = diag _ _ from rfl,diag_low,inv_inv]
  refine ⟨fun n => d n * u,fun n => T.H.mul_mem (hd n) hu,?_⟩
  simp only [he]
  have ht := continuous_low.continuousAt.tendsto.comp
    ((ha.mul (tendsto_const_nhds (x := b))).mul ha)
  simpa only [Function.comp_def,zero_mul,low_zero] using ht

end Twins
end
end FreeCenter
