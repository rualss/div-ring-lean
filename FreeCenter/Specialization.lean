module

public import FreeCenter.Universal

/-! Matrix-valued tests for rational expressions, implementing the
Schur complement step of `rem:full` (lines 288–294). -/

@[expose] public section

namespace FreeCenter

open Matrix

variable {R S D : Type*} [Ring R] [Ring S] [DivisionRing D]
  {n m k : Type} [Fintype n] [Fintype m] [Fintype k] [DecidableEq n] [DecidableEq m]
  [DecidableEq k]

/-- Linear representation with a square matrix of outputs. -/
def MatrixOutput (i : R →+* S) (A : Matrix n n R) (p : Matrix m n R) (q : Matrix n m R)
    (X : Matrix m m S) : Prop :=
  IsUnit (A.map i) ∧ ∃ v : Matrix n m S, A.map i * v = q.map i ∧ p.map i * v = X

namespace MatrixOutput

variable {i : R →+* S} {A : Matrix n n R} {p : Matrix m n R} {q : Matrix n m R}
  {B : Matrix k k R} {r : Matrix m k R} {s : Matrix k m R} {X Y : Matrix m m S}

theorem border (h : MatrixOutput i A p q X) :
    IsUnit ((fromBlocks A q (-p) 0).map i) ↔ IsUnit X := by
  obtain ⟨hu, v, hv, he⟩ := h
  rw [fromBlocks_map, Matrix.map_neg _ (map_neg i), Matrix.map_zero _ (map_zero i),
    unit_schur_iff _ _ hu hv, Matrix.neg_mul, he, sub_neg_eq_add, zero_add]

omit [Fintype m] [DecidableEq m] in
theorem add (h : MatrixOutput i A p q X) (h' : MatrixOutput i B r s Y) :
    MatrixOutput i (fromBlocks A 0 0 B) (fromCols p r) (fromRows q s) (X + Y) := by
  obtain ⟨hu, v, hv, he⟩ := h
  obtain ⟨ht, w, hw, hd⟩ := h'
  refine ⟨?_, fromRows v w, ?_, ?_⟩
  · rw [fromBlocks_map, Matrix.map_zero i (map_zero i), Matrix.map_zero i (map_zero i)]
    exact unit_upper hu _ ht
  · simp only [fromBlocks_map, fromRows_map, Matrix.map_zero i (map_zero i),
      fromBlocks_mul_fromRows, hv, hw, Matrix.zero_mul, zero_add, add_zero]
  · rw [fromCols_map, fromCols_mul_fromRows, he, hd]

theorem zero (f : R →+* S) (m : Type) :
    MatrixOutput f (1 : Matrix Unit Unit R) 0 0 (0 : Matrix m m S) := by
  refine ⟨?_, 0, ?_, ?_⟩
  · rw [Matrix.map_one _ (map_zero f) (map_one f)]
    exact isUnit_one
  · rw [Matrix.mul_zero, Matrix.map_zero f (map_zero f)]
  · rw [Matrix.mul_zero]

omit [Fintype m] in
/-- Place a scalar linear representation at one matrix entry. -/
theorem single {a : Matrix Unit n R} {b : Matrix n Unit R} {x : S}
    (h : Outputs i A a b x) (j l : m) :
    MatrixOutput i A (Matrix.single j () (1 : R) * a) (b * Matrix.single () l (1 : R))
      (Matrix.single j l x) := by
  obtain ⟨hu, v, hv, he⟩ := h
  refine ⟨hu, v * Matrix.single () l (1 : S), ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hv, Matrix.map_mul, Matrix.map_single, map_one]
  · rw [Matrix.map_mul, Matrix.map_single, map_one, Matrix.mul_assoc, ← Matrix.mul_assoc (a.map i),
      he, show cell x = Matrix.single () () x by ext u v; simp [cell],
      Matrix.single_mul_single_same, mul_one, Matrix.single_mul_single_same, one_mul]

end MatrixOutput

variable {i : R →+* D} {j : R →+* S}

/-- A common linear system computes X before and Y after substitution. -/
def MatrixLinked (i : R →+* D) (j : R →+* S) (X : Matrix n n D) (Y : Matrix n n S) : Prop :=
  ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m)
    (A : Matrix m m R) (p : Matrix n m R) (q : Matrix m n R),
    MatrixOutput i A p q X ∧ MatrixOutput j A p q Y

namespace MatrixLinked

variable {X X' : Matrix n n D} {Y Y' : Matrix n n S}

theorem zero (i : R →+* D) (j : R →+* S) (n : Type) :
    MatrixLinked i j (0 : Matrix n n D) 0 :=
  ⟨Unit, inferInstance, inferInstance, _, _, _, MatrixOutput.zero i n, MatrixOutput.zero j n⟩

omit [Fintype n] [DecidableEq n] in
theorem add (h : MatrixLinked i j X Y) (h' : MatrixLinked i j X' Y') :
    MatrixLinked i j (X + X') (Y + Y') := by
  obtain ⟨m, _, _, _, _, _, a, b⟩ := h
  obtain ⟨k, _, _, _, _, _, c, d⟩ := h'
  exact ⟨m ⊕ k, inferInstance, inferInstance, _, _, _, a.add c, b.add d⟩

omit [Fintype n] [DecidableEq n] in
theorem sum {ι : Type*} (s : Finset ι) (x : ι → Matrix n n D) (y : ι → Matrix n n S)
    (h : ∀ a, MatrixLinked i j (x a) (y a)) :
    MatrixLinked i j (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero _ _ _
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (h a).add ih

theorem expand_single {T : Type*} [Ring T] (A : Matrix n n T) :
      A = ∑ a, ∑ b, Matrix.single a b (A a b) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

/-- Different entries may have completely unrelated denominators. -/
theorem of_entries (h : ∀ a b, Linked i j (X a b) (Y a b)) : MatrixLinked i j X Y := by
  rw [expand_single X, expand_single Y]
  apply sum
  intro a
  apply sum
  intro b
  obtain ⟨m, _, _, _, _, _, hx, hy⟩ := h a b
  exact ⟨m, inferInstance, inferInstance, _, _, _, MatrixOutput.single hx a b,
    MatrixOutput.single hy a b⟩

theorem unit [RankCondition S] (h : MatrixLinked i j X Y) (hi : InvertsFull i)
    (hy : IsUnit Y) : IsUnit X := by
  obtain ⟨m, _, _, _, _, _, hx, hy'⟩ := h
  exact hx.border.mp (hi _ _ (Full.of_unit_map j (hy'.border.mpr hy)))

end MatrixLinked

namespace Linked

theorem unit_of_specialization [RankCondition S] {x : D} {y : S}
    (h : Linked i j x y) (hi : InvertsFull i) (hy : IsUnit y) : IsUnit x := by
  obtain ⟨n, _, _, _, _, _, a, b⟩ := h
  exact a.border.mp (hi _ _ (Full.of_unit_map j (b.border.mpr hy)))

theorem inv_of_specialization {T : Type*} [DivisionRing T] {j : R →+* T}
    {x : D} {y : T} (h : Linked i j x y) (hi : InvertsFull i) (hy : y ≠ 0) :
    Linked i j x⁻¹ y⁻¹ :=
  h.inv (h.unit_of_specialization hi (isUnit_iff_ne_zero.mpr hy)).ne_zero (mul_inv_cancel₀ hy)

end Linked
end FreeCenter
