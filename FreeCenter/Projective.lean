module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Center
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Projective units and their derived subgroup, as in §1 of FreeCenter-halmos.tex. -/

@[expose] public section

namespace FreeCenter

variable (D : Type*) [DivisionRing D]

/-- The projective unit group. In a division ring every nonzero scalar is a unit. -/
abbrev ProjectiveUnits := Dˣ ⧸ Subgroup.center Dˣ

/-- The quotient map sending a unit to its projective class. -/
def project : Dˣ →* ProjectiveUnits D := QuotientGroup.mk' (Subgroup.center Dˣ)

/-- The subgroup denoted by P(D) in the paper. -/
abbrev projectiveCommutator : Subgroup (ProjectiveUnits D) :=
  commutator (ProjectiveUnits D)

/-- The kernel consists exactly of units from the ring center. -/
theorem mem_ker_project_iff (x : Dˣ) :
    x ∈ (project D).ker ↔ (x : D) ∈ Subring.center D := by
  rw [project, QuotientGroup.ker_mk']
  change x ∈ Set.center Dˣ ↔ (x : D) ∈ Set.center D
  rw [Set.center_units_eq]
  rfl

/-- Projection takes the full derived subgroup onto P(D). -/
theorem map_commutator_project :
    (commutator Dˣ).map (project D) = projectiveCommutator D := by
  rw [map_commutator_eq, project,
    MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
  rfl

/-- The general form of the identification after Theorem A. Here the denominator
is the intersection with the scalar units. Theorem 1(ii) will give containment. -/
noncomputable def projectiveCommutatorEquiv :
    (commutator Dˣ ⧸ (Subgroup.center Dˣ).subgroupOf (commutator Dˣ)) ≃*
      projectiveCommutator D := by
  let f := (project D).comp (commutator Dˣ).subtype
  have hk : f.ker = (Subgroup.center Dˣ).subgroupOf (commutator Dˣ) := by
    change (project D).ker.comap _ = _
    rw [project, QuotientGroup.ker_mk']
    rfl
  have hr : f.range = projectiveCommutator D := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, map_commutator_project]
  exact (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hr))

end FreeCenter
