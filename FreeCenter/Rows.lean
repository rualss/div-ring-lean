module

public import FreeCenter.Sylvester

/-! Dependence of finite row families, used to impose the inverse-matrix
relations in the construction of fractions for `base:cohn`. -/

@[expose] public section

namespace FreeCenter

open Matrix

variable {R X : Type*} [Ring R] {n m k : Type} [Fintype n] [Fintype m] [Fintype k]

/-- Row span over a possibly noncommutative ring. The column index X
need not be finite. -/
def rowSpan (A : Matrix n X R) : Submodule R (X → R) :=
  Submodule.span R (Set.range A.row)

omit [Fintype n] in
theorem row_mem (A : Matrix n X R) (a : n) : A.row a ∈ rowSpan A :=
  Submodule.subset_span ⟨a, rfl⟩

omit [Fintype n] in
theorem rowSpan_le {A : Matrix n X R} {P : Submodule R (X → R)} :
    rowSpan A ≤ P ↔ ∀ a, A.row a ∈ P := by
  rw [rowSpan, Submodule.span_le, Set.range_subset_iff]
  rfl

theorem mem_rowSpan {A : Matrix n X R} {y : X → R} :
    y ∈ rowSpan A ↔ ∃ v, Matrix.vecMul v A = y := by
  rw [rowSpan, ← range_vecMulLinear]
  exact LinearMap.mem_range

omit [Fintype n] in
theorem rowSpan_factor {A : Matrix n X R} {C : Matrix m X R} :
    rowSpan A ≤ rowSpan C ↔ ∃ B : Matrix n m R, B * C = A := by
  rw [rowSpan_le]
  simp only [mem_rowSpan]
  constructor
  · intro h
    choose v hv using h
    refine ⟨Matrix.of v, ?_⟩
    ext a b
    exact congrFun (hv a) b
  · rintro ⟨B, rfl⟩ a
    exact ⟨B.row a, rfl⟩

omit [Fintype n] [Fintype m] in
theorem rowSpan_fromRows (A : Matrix n X R) (B : Matrix m X R) :
    rowSpan (fromRows A B) = rowSpan A ⊔ rowSpan B := by
  apply le_antisymm
  · rw [rowSpan_le]
    rintro (a | b)
    · exact (le_sup_left : rowSpan A ≤ rowSpan A ⊔ rowSpan B) (row_mem A a)
    · exact (le_sup_right : rowSpan B ≤ rowSpan A ⊔ rowSpan B) (row_mem B b)
  · rw [sup_le_iff, rowSpan_le, rowSpan_le]
    exact ⟨fun a => row_mem _ (Sum.inl a), fun b => row_mem _ (Sum.inr b)⟩

/-- A lower bound on the number of rows necessary to span an indicated
submodule. This is a bound on inner rank. -/
def Needs (P : Submodule R (X → R)) (r : ℕ) : Prop :=
  ∀ (m : Type) [Fintype m] (C : Matrix m X R), P ≤ rowSpan C → r ≤ Fintype.card m

/-- A full minor certifies the required lower bound. -/
theorem needs_of_minor (A : Matrix n X R) (π : n → X) (ha : Full (A.submatrix id π)) :
    Needs (rowSpan A) (Fintype.card n) := by
  intro m _ C h
  obtain ⟨B, hb⟩ := rowSpan_factor.mp h
  apply ha m B (C.submatrix id π)
  rw [← hb, Matrix.submatrix_mul B C _ id _ Function.bijective_id, submatrix_id_id]

/-- Simultaneous compression of two families both spanning P. -/
theorem RankSplit.common (h : RankSplit R) {P : Submodule R (X → R)} {r : ℕ}
    (hr : Needs P r) (F : Matrix n X R) (hF : P = rowSpan F)
    {C : Matrix m X R} {E : Matrix k X R} (hc : P ≤ rowSpan C) (he : P ≤ rowSpan E)
    (mc : Fintype.card m ≤ r) (me : Fintype.card k ≤ r) :
    ∃ (l : Type) (_ : Fintype l) (Z : Matrix l X R), Fintype.card l ≤ r ∧
      rowSpan C ≤ rowSpan Z ∧ rowSpan E ≤ rowSpan Z := by
  subst P
  obtain ⟨A, ha⟩ := rowSpan_factor.mp hc
  obtain ⟨B, hb⟩ := rowSpan_factor.mp he
  have bound (p : Type) [Fintype p] (L : Matrix n p R) (M : Matrix p m R)
      (hl : L * M = A) : r ≤ Fintype.card p := by
    apply hr p (M * C)
    exact rowSpan_factor.mpr ⟨L, by rw [← Matrix.mul_assoc, hl, ha]⟩
  obtain ⟨l, _, Z, hl, h₁, h₂⟩ := h.merge A B C E (ha.trans hb.symm) r bound
  exact ⟨l, inferInstance, Z, by omega, rowSpan_factor.mpr h₁, rowSpan_factor.mpr h₂⟩

/-- If the rows of AY already fit into a given span, and A is full, the
rows of Y can be added without increasing the number of generators. -/
theorem RankSplit.desaturate (h : RankSplit R) {A : Matrix n n R} (ha : Full A)
    (Y : Matrix n X R) (C : Matrix m X R) (hy : rowSpan (A * Y) ≤ rowSpan C) :
    ∃ (l : Type) (_ : Fintype l) (Z : Matrix l X R), Fintype.card l ≤ Fintype.card m ∧
      rowSpan Y ≤ rowSpan Z ∧ rowSpan C ≤ rowSpan Z := by
  obtain ⟨B, hb⟩ := rowSpan_factor.mp hy
  obtain ⟨l, _, Z, hl, h₁, h₂⟩ := h.merge A B Y C hb.symm _ ha
  exact ⟨l, inferInstance, Z, by omega, rowSpan_factor.mpr h₁, rowSpan_factor.mpr h₂⟩

end FreeCenter
