module

public import FreeCenter.Density.Center

/-! Four factors and density of normal subgroups, `lem:four` and
the first assertion of `thm:dense`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Series Plane Filter Topology

theorem four_approx (h : T.Rich) {g : T.N} (hg : ¬Scalar (T.matrixN g).val)
    {x : T.MatUnits} (hx : Transvection x) {U : Set T.MatUnits} (hu : IsOpen U) (hu' : x ∈ U) :
    ∃ p q r s : T.N, T.matrixN (four g p q r s) ∈ U := by
  obtain ⟨p,q,r,s,he⟩ := (T.four_transvections h hg hx).approximate T.toH (T.dense_N h) hu hu'
  exact ⟨p,q,r,s,by rw [map_four]; exact he⟩

theorem normal_closure_H (h : T.Rich) (M : Subgroup T.N) [M.Normal] {g : T.N}
    (hm : g ∈ M) (hg : ¬Scalar (T.matrixN g).val) :
    (M.map T.matrixN).topologicalClosure = T.H := by
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal _ _ T.closed_H
    rintro _ ⟨x,_,rfl⟩
    exact T.weight_N x.prop
  rw [← T.all_transvections h,Subgroup.closure_le]
  intro x hx
  apply mem_closure_iff.mpr
  intro U hu hu'
  obtain ⟨p,q,r,s,he⟩ := T.four_approx h hg hx hu hu'
  exact ⟨_,he,_,four_mem hm p q r s,rfl⟩

end Twins

namespace Limits

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}
    (L : Limits I) [Nonempty ι]

open Twins Plane

theorem density :
    DenseRange L.twins.matrixUnits ∧ Continuous L.twins.indexChar ∧
    (∀ x, degree L.twins.indexChar (L.twins.matrixUnits x) = -degree L.twins.χ x) ∧
    L.twins.matrixN.range.topologicalClosure = L.twins.H ∧
    Subgroup.closure {x : L.twins.MatUnits | Transvection x} = L.twins.H ∧
    Group.IsPerfect L.twins.H :=
  ⟨L.twins.dense_units,L.twins.continuous_index,L.twins.character L.rich,
    L.twins.closure_N L.rich,L.twins.all_transvections L.rich,L.twins.perfect_H L.rich⟩

theorem factor_four (M : Subgroup L.twins.N) [M.Normal] {g : L.twins.N} (hm : g ∈ M)
    (hg : g.val ∉ Scalars k L.twins.D) :
    (∀ x : L.twins.MatUnits, Transvection x → ByFour L.twins.H (L.twins.matrixN g) x) ∧
    (M.map L.twins.matrixN).topologicalClosure = L.twins.H := by
  have hn : ¬Scalar (L.twins.matrixN g).val := fun he =>
    hg ((L.matrix_scalar_iff g.val).mp he)
  exact ⟨fun _ => L.twins.four_transvections L.rich hn,L.twins.normal_closure_H L.rich M hm hn⟩

end Limits
end
end FreeCenter
