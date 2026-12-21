module

public import FreeCenter.Requests

/-! A consistent module of relations for `base:cohn`.
Rows are imposed together with all of their consequences under full
square systems. We prove that the distinguished coordinate is still nonzero. -/

@[expose] public section

namespace FreeCenter.Request

open Matrix

variable {R : Type*} [Ring R]

/-- Adding P to the finite set of equations does not increase its inner
rank. The witness is a common generating family of bounded size. -/
def Fits (s : Finset (Request R)) (P : Submodule R (Coord R → R)) : Prop :=
  ∃ (m : Type) (_ : Fintype m) (C : Matrix m (Coord R) R),
    Fintype.card m ≤ weight s ∧ equations s ≤ rowSpan C ∧ P ≤ rowSpan C

def Dependent (P : Submodule R (Coord R → R)) : Prop :=
  ∃ s : Finset (Request R), Fits s P

variable {s t : Finset (Request R)} {P Q : Submodule R (Coord R → R)}

theorem Dependent.mono (hp : Dependent P) (h : Q ≤ P) : Dependent Q := by
  obtain ⟨s, m, _, C, hC, h₁, h₂⟩ := hp
  exact ⟨s, m, inferInstance, C, hC, h₁, h.trans h₂⟩

variable [Nontrivial R] (h : RankSplit R)
include h

theorem finite_frame (s : Finset (Request R)) :
    ∃ (n : Type) (_ : Fintype n) (A : Matrix n (Coord R) R),
      Fintype.card n = weight s ∧ rowSpan A = equations s ∧
        Needs (equations s) (weight s) := by
  obtain ⟨n, _, A, p, hc, hr, hp⟩ := frame h s false
  simp only [Bool.toNat_false, add_zero, extra, Bool.false_eq_true, ↓reduceIte, sup_bot_eq] at hc hr
  exact ⟨n, inferInstance, A, hc, hr, by rw [← hc, ← hr]; exact needs_of_minor A p hp⟩

theorem equations_dependent (s : Finset (Request R)) : Dependent (equations s) := by
  obtain ⟨n, _, A, hc, hr, _⟩ := finite_frame h s
  exact ⟨s, n, inferInstance, A, hc.le, hr.ge, hr.ge⟩

/-- Add all missing equation blocks, paying only their actual sizes. -/
theorem Fits.extend (hp : Fits s P) (hst : s ⊆ t) : Fits t P := by
  classical
  obtain ⟨m, _, C, hc, h₁, h₂⟩ := hp
  obtain ⟨n, _, A, ha, hr, _⟩ := finite_frame h (t \ s)
  refine ⟨n ⊕ m, inferInstance, fromRows A C, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, ha]
    exact (Nat.add_le_add_left hc _).trans_eq (Finset.sum_sdiff hst)
  · rw [rowSpan_fromRows, hr]
    refine iSup₂_le fun j hj => ?_
    by_cases hjs : j ∈ s
    · exact ((rel_le hjs).trans h₁).trans le_sup_right
    · exact (rel_le (Finset.mem_sdiff.mpr ⟨hj, hjs⟩)).trans le_sup_left
  · rw [rowSpan_fromRows]
    exact h₂.trans le_sup_right

theorem Dependent.sup (hp : Dependent P) (hq : Dependent Q) : Dependent (P ⊔ Q) := by
  classical
  obtain ⟨s, hs⟩ := hp
  obtain ⟨t, ht⟩ := hq
  let u := s ∪ t
  obtain ⟨m, _, C, hc, h₁, h₂⟩ := hs.extend h (Finset.subset_union_left (s₂ := t))
  obtain ⟨k, _, E, he, h₃, h₄⟩ := ht.extend h (Finset.subset_union_right (s₁ := s))
  obtain ⟨n, _, A, _, hr, hp⟩ := finite_frame h u
  obtain ⟨l, _, Z, hl, h₅, h₆⟩ := h.common hp A hr.symm h₁ h₃ hc he
  exact ⟨u, l, inferInstance, Z, hl, h₁.trans h₅, sup_le (h₂.trans h₅) (h₄.trans h₆)⟩

theorem not_dependent_axis : ¬ Dependent (Submodule.span R {axis none}) := by
  rintro ⟨s, m, _, C, hc, h₁, h₂⟩
  obtain ⟨n, _, A, p, hn, hr, hp⟩ := frame h s true
  have he : rowSpan A ≤ rowSpan C := by
    rw [hr]
    exact sup_le h₁ h₂
  have := needs_of_minor A p hp m C he
  rw [hn, Bool.toNat_true] at this
  omega

/-- The submodule of consequences of finite families of relations. -/
def relations : Submodule R (Coord R → R) where
  carrier := {x | Dependent (Submodule.span R {x})}
  zero_mem' := by
    apply (equations_dependent h ∅).mono
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact zero_mem _
  add_mem' := by
    intro x y hx hy
    apply (Dependent.sup h hx hy).mono
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact add_mem (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  smul_mem' := by
    intro a x hx
    apply Dependent.mono hx
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _))

theorem axis_notMem : axis none ∉ relations h := not_dependent_axis h

theorem Dependent.le (hp : Dependent P) : P ≤ relations h := by
  intro x hx
  exact hp.mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))

theorem rel_mem (j : Request R) (a : j.n) : (rel j).row a ∈ relations h :=
  (equations_dependent h {j}).le h (rel_le (Finset.mem_singleton_self j) (row_mem _ a))

theorem dependent_finite {X : Set (Coord R → R)} (hx : X.Finite) (he : X ⊆ relations h) :
    Dependent (Submodule.span R X) := by
  induction X, hx using Set.Finite.induction_on with
  | empty => rw [Submodule.span_empty]; exact (equations_dependent h ∅).mono bot_le
  | @insert x s _ _ ih =>
    rw [Submodule.span_insert]
    exact Dependent.sup h (he (Set.mem_insert _ _)) (ih ((Set.subset_insert _ _).trans he))

/-- The relation module is saturated for every full matrix. -/
theorem saturated {n : Type} [Fintype n] {A : Matrix n n R} (ha : Full A)
    (Y : Matrix n (Coord R) R) (hy : rowSpan (A * Y) ≤ relations h) :
    rowSpan Y ≤ relations h := by
  have he := dependent_finite h (Set.finite_range (A * Y).row) (Submodule.span_le.mp hy)
  obtain ⟨s, m, _, C, hc, h₁, h₂⟩ := he
  obtain ⟨l, _, Z, hl, h₃, h₄⟩ := h.desaturate ha Y C h₂
  exact Dependent.le h ⟨s, l, inferInstance, Z, hl.trans hc, h₁.trans h₄, h₃⟩

end FreeCenter.Request
