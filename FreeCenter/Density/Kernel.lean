module

public import FreeCenter.Density.Whitehead
public import FreeCenter.Density.Approximation

/-! Perfection and the two closure statements in `lem:density`.
We use the openness of the zero level of the character to pass
directly from G to N. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Series Plane Filter Topology

open scoped commutatorElement

def constUnit (x : T.Eˣ) : T.Seriesˣ := Units.map (constant T).toMonoidHom x

theorem constUnit_val (x : T.Eˣ) :
    (T.constUnit x : T.Series) = constant T x := rfl

theorem constUnit_order (x : T.Eˣ) : ord (T.constUnit x : T.Series) = 0 :=
  ord_single _ x.ne_zero

theorem constUnit_ne {x : T.Eˣ} (hx : (x : T.E) ≠ 1) : (T.constUnit x : T.Series) - 1 ≠ 0 :=
  sub_ne_zero.mpr (fun he => hx ((constant T).injective (he.trans (map_one _).symm)))

theorem low_mem (x : T.Series) : low x ∈ T.H := T.weight_low x
theorem up_mem (x : T.Series) : up x ∈ T.H := T.weight_up x

theorem diag_mem {a b : T.Seriesˣ} (h : ord (a : T.Series) + ord (b : T.Series) = 0) :
    diag a b ∈ T.H := (T.weight_diag a b).trans h

theorem perfect_H (h : T.Rich) : Group.IsPerfect T.H := by
  let e := T.constUnit T.c
  have he : (e : T.Series) - 1 ≠ 0 := T.constUnit_ne (fun hu =>
    transcendental_not_scalar h.trans (hu ▸ one_mem _))
  have hd : diag 1 e ∈ T.H ∧ diag e 1 ∈ T.H :=
    ⟨T.diag_mem (by rw [Units.val_one,ord_one,T.constUnit_order,add_zero]),
     T.diag_mem (by rw [Units.val_one,ord_one,T.constUnit_order,add_zero])⟩
  apply Subgroup.isPerfect_iff.mpr
  apply le_antisymm (Subgroup.commutator_le_self _)
  apply T.generated_by_elementary h
  rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩)
  · have hm := Subgroup.commutator_mem_commutator hd.1 (T.low_mem (((e : T.Series)-1)⁻¹*x))
    rwa [comm_low,mul_inv_cancel_left₀ he] at hm
  · have hm := Subgroup.commutator_mem_commutator hd.2 (T.up_mem (((e : T.Series)-1)⁻¹*x))
    rwa [comm_up,mul_inv_cancel_left₀ he] at hm

def matrixN : T.N →* T.MatUnits := T.matrixUnits.comp T.N.subtype

def toH : T.N →* T.H :=
  T.matrixN.codRestrict _ (fun x => T.weight_N x.prop)

theorem matrixN_val (x : T.N) : T.matrixN x = T.matrixUnits x := rfl
theorem toH_val (x : T.N) : (T.toH x : T.MatUnits) = T.matrixN x := rfl

theorem N_to_H : T.matrixN.range ≤ T.H := by
  rintro _ ⟨x,rfl⟩
  exact T.weight_N x.prop

theorem closure_N (h : T.Rich) : T.matrixN.range.topologicalClosure = T.H := by
  refine le_antisymm (T.matrixN.range.topologicalClosure_minimal T.N_to_H T.closed_H) ?_
  intro g hg
  apply mem_closure_iff.mpr
  intro U hu hU
  obtain ⟨x,hx,hx'⟩ := T.dense_units.exists_mem_open (hu.inter T.open_H) ⟨g,hU,hg⟩
  exact ⟨_,hx,⟨x,(T.in_H_iff h x).mp hx'⟩,rfl⟩

theorem dense_N (h : T.Rich) : DenseRange T.toH := by
  apply dense_iff_inter_open.mpr
  intro U hu hn
  have hv : IsOpen (Subtype.val '' U : Set T.MatUnits) :=
    T.open_H.isOpenMap_subtypeVal _ hu
  obtain ⟨x,g,hg,he⟩ := T.dense_units.exists_mem_open hv (hn.image _)
  have hx : T.matrixUnits x ∈ T.H := he ▸ g.prop
  exact ⟨g,hg,⟨x,(T.in_H_iff h x).mp hx⟩,Subtype.ext he.symm⟩

theorem density (h : T.Rich) :
    DenseRange T.matrixUnits ∧ Continuous T.indexChar ∧
    (∀ x, degree T.indexChar (T.matrixUnits x) = -degree T.χ x) ∧
    T.matrixN.range.topologicalClosure = T.H ∧
    Subgroup.closure T.elementary = T.H ∧ Group.IsPerfect T.H :=
  ⟨T.dense_units,T.continuous_index,T.character h,T.closure_N h,T.H_generated h,T.perfect_H h⟩

end Twins
end
end FreeCenter
