module

public import FreeCenter.Density.Pivot
public import Mathlib.Topology.Algebra.Group.Units

/-! The unit topology on GL₂ is exactly the open subspace topology,
also for noncommutative topological division rings. This supplies
the topology used in `aux:embedding`, `lem:density`, `thm:dense`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Plane

variable {F : Type*} [DivisionRing F]


open Filter Topology

variable [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]

omit [T2Space F] in
theorem continuous_low : Continuous (low (F := F)) := by
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [low_val] <;> fun_prop

omit [T2Space F] in
theorem continuous_up : Continuous (up (F := F)) := by
  simp_rw [show (up : F → GL₂ F) = fun x => swap * low x * swap from
    funext (fun x => (swap_low x).symm)]
  exact (continuous_const.mul continuous_low).mul continuous_const

omit [T2Space F] in
theorem continuous_diag : Continuous (fun p : Fˣ × Fˣ => diag p.1 p.2) := by
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [diag_val] <;> fun_prop (disch := simp)

omit [DivisionRing F] [IsTopologicalDivisionRing F] [T2Space F] in
theorem entry (i j) : Continuous (fun A : Mat F => A i j) :=
  continuous_id.matrix_elem _ _

omit [T2Space F] in
theorem continuous_schur {A : Mat F} (h : A 0 0 ≠ 0) : ContinuousAt schur A :=
  (entry _ _).continuousAt.sub (((entry _ _).continuousAt.mul
    ((entry _ _).continuousAt.inv₀ h)).mul (entry _ _).continuousAt)

open Classical in
def unit (x : F) : Fˣ := if h : x ≠ 0 then Units.mk0 _ h else 1

omit [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F] in
theorem unit_eq {x : F} (h : x ≠ 0) : unit x = Units.mk0 _ h := dite_eq_left h

theorem continuous_unit {x : F} (h : x ≠ 0) : ContinuousAt unit x := by
  apply Units.isEmbedding_val₀.toIsInducing.continuousAt_iff.mpr
  apply continuousAt_id.congr
  exact (continuousAt_id.eventually_ne h).mono (fun y hy => by
    change y = (unit y : F)
    change y ≠ 0 at hy
    rw [unit_eq hy,Units.val_mk0])

def chart (A : Mat F) : GL₂ F :=
  low (A 1 0 * (A 0 0)⁻¹) * diag (unit (A 0 0)) (unit (schur A)) * up ((A 0 0)⁻¹ * A 0 1)

omit [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F] in
theorem chart_val {A : Mat F} (ha : A 0 0 ≠ 0) (hd : schur A ≠ 0) : (chart A).val = A := by
  rw [chart,unit_eq ha,unit_eq hd,factor]

theorem continuous_chart {A : Mat F} (ha : A 0 0 ≠ 0) (hd : schur A ≠ 0) :
    ContinuousAt chart A := by
  have hi := (entry 0 0).continuousAt.inv₀ ha
  have hl := continuous_low.continuousAt.comp ((entry 1 0).continuousAt.mul hi)
  have hu := continuous_up.continuousAt.comp (hi.mul (entry 0 1).continuousAt)
  have hg := continuous_diag.continuousAt.comp
    (((continuous_unit ha).comp (f := fun a : Mat F => a 0 0) (entry 0 0).continuousAt).prodMk
      ((continuous_unit hd).comp (continuous_schur ha)))
  exact (hl.mul hg).mul hu

theorem open_units : IsOpenUnits (Mat F) := by
  refine ⟨.of_continuous_injective_isOpenMap Units.continuous_val Units.val_injective ?_⟩
  apply (IsTopologicalGroup.isOpenMap_iff_nhds_one (f := Units.coeHom (Mat F))).mpr
  have ha : (1 : Mat F) 0 0 ≠ 0 := by simp
  have hd : schur (1 : Mat F) ≠ 0 := by simp [schur]
  have he : chart (1 : Mat F) = 1 := Units.ext (chart_val ha hd)
  apply le_map_of_right_inverse (mba := chart)
  · filter_upwards [(entry 0 0).continuousAt.eventually_ne ha,
      (continuous_schur ha).eventually_ne hd] with A h h'
    exact chart_val h h'
  · change Tendsto chart (𝓝 (1 : Mat F)) (𝓝 1)
    rw [← he]
    exact continuous_chart ha hd

theorem open_val : IsOpenEmbedding (Units.val : GL₂ F → Mat F) :=
  (open_units (F := F)).isOpenEmbedding_unitsVal


omit [DivisionRing F] [IsTopologicalDivisionRing F] [T2Space F] in
theorem matrix_tendsto {ι : Type*} {l : Filter ι} {f : ι → Mat F} {A : Mat F} :
    Tendsto f l (𝓝 A) ↔ ∀ i j, Tendsto (fun n => f n i j) l (𝓝 (A i j)) := by
  change Tendsto (fun n i j => f n i j) l (𝓝 (fun i j => A i j)) ↔ _
  exact (tendsto_pi_nhds (A := fun _ : Fin 2 => Fin 2 → F)
      (f := fun n i j => f n i j) (g := fun i j => A i j) (u := l)).trans
    (forall_congr' (fun i => tendsto_pi_nhds))

end Plane

namespace Twins.Series

open Filter Topology

variable {k : Type v} [Field k] {T : Twins.{u} k} {ι : Type*} {l : Filter ι}

/-- The t-adic topology of the plane in line 1262. -/
theorem plane_tendsto {f : ι → Fin 2 → T.Series} {x : Fin 2 → T.Series} :
    Tendsto f l (𝓝 x) ↔ ∀ i m, ∀ᶠ n in l, AtLeast m (f n i - x i) := by
  simp only [tendsto_pi_nhds,converges]

theorem group_tendsto {f : ι → T.MatUnits} {g : T.MatUnits} :
    Tendsto f l (𝓝 g) ↔ ∀ i j m, ∀ᶠ n in l, AtLeast m ((f n).val i j - g.val i j) := by
  rw [Plane.open_val.toIsEmbedding.tendsto_nhds_iff,Plane.matrix_tendsto]
  simp only [converges,Function.comp_apply]

end Twins.Series
end
end FreeCenter
