module

public import FreeCenter.Amalgam.WordGrowth
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Individual factor bases and the final-letter independence test
for the normal form in `base:cohn`. -/

@[expose] public section

namespace FreeCenter.Amalgam.Pair

universe u

variable {R : Type u} [Ring R] (P : Pair R)

/-- Representatives of a left K-basis modulo the copy of K. Adjoining
1 gives a left basis of the indicated factor. -/
structure FactorBasis (i : Bool) where
  α : Type u
  e : α → R
  mem : ∀ j, e j ∈ P.side i
  span : ∀ x ∈ P.side i, ∃ (s : Finset α) (c : α → P.K), x - ∑ j ∈ s, (c j : R) * e j ∈ P.K
  indep : ∀ (s : Finset α) (c : α → P.K), (∑ j ∈ s, (c j : R) * e j) ∈ P.K →
    ∀ j ∈ s, c j = 0

variable [Nontrivial R]

theorem factor_basis (i : Bool) : Nonempty (P.FactorBasis i) := by
  let _ := DivisionRing.ofIsUnitOrEqZero P.div
  let _ : Module P.K R := Module.compHom R P.K.subtype
  let S : Submodule P.K R :=
    { (P.side i).toAddSubgroup with
      smul_mem' := fun a _ hx => (P.side i).mul_mem (P.le i a.prop) hx }
  let Z : Submodule P.K S :=
    { carrier := {x | (x : R) ∈ P.K}
      zero_mem' := P.K.zero_mem
      add_mem' := fun hx hy => P.K.add_mem hx hy
      smul_mem' := fun a _ hx => P.K.mul_mem a.prop hx }
  let b := Module.Basis.ofVectorSpace P.K (S ⧸ Z)
  choose e he using fun j => Z.mkQ_surjective (b j)
  refine ⟨⟨_, fun j => (e j : R), fun j => (e j).prop, ?_, ?_⟩⟩
  · intro x hx
    let y : S := ⟨x, hx⟩
    let c := b.repr (Z.mkQ y)
    refine ⟨c.support, c, ?_⟩
    have hh : y - ∑ j ∈ c.support, c j • e j ∈ Z := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero]
      simp_rw [map_smul, he]
      exact (b.linearCombination_repr _).symm
    change ((y - ∑ j ∈ c.support, c j • e j : S) : R) ∈ P.K at hh
    rw [Submodule.coe_sub, Submodule.coe_sum] at hh
    exact hh
  · intro s c h
    apply (linearIndependent_iff'.mp b.linearIndependent) s c
    have hz : (∑ j ∈ s, c j • e j) ∈ Z := by
      change ((∑ j ∈ s, c j • e j : S) : R) ∈ P.K
      rw [Submodule.coe_sum]
      exact h
    have h' := (Submodule.Quotient.mk_eq_zero Z).mpr hz
    rw [← Submodule.mkQ_apply, map_sum] at h'
    simpa only [map_smul, he] using h'

/-- The row of one-entry columns obtained by grouping reduced words by
their final letter. If it has no top part ending on side i, then every
prefix coefficient already ends on side i one layer earlier. -/
theorem prefix_test {i : Bool} (b : P.FactorBasis i) {d : ℕ}
    (s : Finset b.α) (x : b.α → Unit → R)
    (hx : ∀ j ∈ s, x j ∈ P.layer Unit d)
    (hs : (∑ j ∈ s, (x j) ▷ b.e j) ∈ P.endLayer Unit (d+1) (!i)) :
    ∀ j ∈ s, x j ∈ P.endLayer Unit d i := by
  intro l hl
  by_contra hn
  obtain ⟨p, hp, him, hz, he⟩ := P.functional ((P.end_stable _ _ _).restrict (P.le _)) hn
  obtain ⟨δ, h₀, hg, hd⟩ := P.separate i p hp
  obtain ⟨h₁, h₂⟩ := P.correction_zero i p δ h₀ hg hd d hz
  let c (j : b.α) : P.K := ⟨p (x j) (), him _⟩
  let t := ∑ j ∈ s, (x j) ▷ b.e j
  have hh : (δ + p) t = ∑ j ∈ s, (p (x j)) ▷ b.e j := by
    unfold t
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hg _ _ (b.mem j)]
    change (δ (x j) + p (x j)) ▷ _ = _
    rw [h₁ _ (hx j hj), zero_add]
  change δ t + p t = _ at hh
  rw [h₂ t hs, zero_add] at hh
  have ho := him t
  rw [hh, Finset.sum_apply] at ho
  have h := b.indep s c ho l hl
  exact one_ne_zero (he.symm.trans (congrArg Subtype.val h))

end FreeCenter.Amalgam.Pair
