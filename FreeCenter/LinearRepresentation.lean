module

public import FreeCenter.Schur
public import Mathlib.LinearAlgebra.Matrix.Unique

/-! Linear representations of rational expressions (`rem:full`, §3).
The constructions are simultaneous in every substitution that makes the
indicated matrices invertible. -/

@[expose] public section

namespace FreeCenter

open Matrix

variable {R S : Type*} [Ring R] [Ring S] {n m : Type} [Fintype n] [Fintype m]
  [DecidableEq n] [DecidableEq m]

/-- View a coefficient as a one by one matrix. -/
abbrev cell : R ≃+* Matrix Unit Unit R := Matrix.uniqueRingEquiv.symm

/-- A linear system with invertible coefficient matrix A realizes the
scalar x as p A⁻¹ q after applying f. -/
def Outputs (f : R →+* S) (A : Matrix n n R) (p : Matrix Unit n R)
    (q : Matrix n Unit R) (x : S) : Prop :=
  IsUnit (A.map f) ∧ ∃ v : Matrix n Unit S, A.map f * v = q.map f ∧ p.map f * v = cell x

namespace Outputs

variable {f : R →+* S} {A : Matrix n n R} {p : Matrix Unit n R}
  {q : Matrix n Unit R} {x y : S}
  {B : Matrix m m R} {r : Matrix Unit m R} {s : Matrix m Unit R}

theorem scalar (f : R →+* S) (a : R) : Outputs f 1 (cell a) 1 (f a) := by
  refine ⟨?_, 1, ?_, ?_⟩
  · rw [Matrix.map_one _ (map_zero f) (map_one f)]
    exact isUnit_one
  · rw [Matrix.mul_one]
  · rw [Matrix.mul_one]
    rfl

theorem neg (hx : Outputs f A p q x) : Outputs f A (-p) q (-x) := by
  obtain ⟨hu, v, hv, he⟩ := hx
  refine ⟨hu, v, hv, ?_⟩
  rw [Matrix.map_neg _ (map_neg f), Matrix.neg_mul, he, map_neg]

theorem add (hx : Outputs f A p q x) (hy : Outputs f B r s y) :
    Outputs f (fromBlocks A 0 0 B) (fromCols p r) (fromRows q s) (x + y) := by
  obtain ⟨hu, v, hv, he⟩ := hx
  obtain ⟨ht, w, hw, hd⟩ := hy
  refine ⟨?_, fromRows v w, ?_, ?_⟩
  · rw [fromBlocks_map, Matrix.map_zero f (map_zero f), Matrix.map_zero f (map_zero f)]
    exact unit_upper hu _ ht
  · simp only [fromBlocks_map, fromRows_map, Matrix.map_zero f (map_zero f),
      fromBlocks_mul_fromRows, hv, hw, Matrix.zero_mul, zero_add, add_zero]
  · rw [fromCols_map, fromCols_mul_fromRows, he, hd, map_add]

theorem mul (hx : Outputs f A p q x) (hy : Outputs f B r s y) :
    Outputs f (fromBlocks A (-(q * r)) 0 B) (fromCols p 0) (fromRows 0 s) (x * y) := by
  obtain ⟨hu, v, hv, he⟩ := hx
  obtain ⟨ht, w, hw, hd⟩ := hy
  refine ⟨?_, fromRows (v * cell y) w, ?_, ?_⟩
  · rw [fromBlocks_map, Matrix.map_zero f (map_zero f)]
    exact unit_upper hu _ ht
  · rw [fromBlocks_map, Matrix.map_zero f (map_zero f), Matrix.map_neg _ (map_neg f),
      Matrix.map_mul, fromBlocks_mul_fromRows, Matrix.zero_mul, zero_add, hw,
      ← Matrix.mul_assoc, hv, Matrix.neg_mul, Matrix.mul_assoc, hd, add_neg_cancel,
      fromRows_map, Matrix.map_zero f (map_zero f)]
  · rw [fromCols_map, Matrix.map_zero f (map_zero f), fromCols_mul_fromRows, Matrix.zero_mul,
      add_zero, ← Matrix.mul_assoc, he, map_mul]

/-- Adjoining the output row and input column explains precisely when
one further inverse is legitimate. -/
theorem border (hx : Outputs f A p q x) :
    IsUnit ((fromBlocks A q (-p) 0).map f) ↔ IsUnit x := by
  obtain ⟨hu, v, hv, he⟩ := hx
  rw [fromBlocks_map, Matrix.map_neg _ (map_neg f), Matrix.map_zero _ (map_zero f),
    unit_schur_iff _ _ hu hv, Matrix.neg_mul, he, sub_neg_eq_add, zero_add,
    isUnit_map_iff cell]

/-- The enlarged system represents the inverse. The product x y = 1 is
recorded explicitly, so the target can be a matrix ring. -/
theorem inv_of_unit (hx : Outputs f A p q x) (hu : IsUnit x) (hxy : x * y = 1) :
    Outputs f (fromBlocks A q (-p) 0) (fromCols 0 1) (fromRows 0 1) y := by
  have hb := hx.border.mpr hu
  obtain ⟨_, v, hv, he⟩ := hx
  refine ⟨hb, fromRows (-(v * cell y)) (cell y), ?_, ?_⟩
  · simp only [fromBlocks_map, fromRows_map, Matrix.map_neg _ (map_neg f),
      Matrix.map_zero _ (map_zero f), Matrix.map_one _ (map_zero f) (map_one f),
      fromBlocks_mul_fromRows, Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc,
      hv, he, Matrix.zero_mul, add_zero, neg_add_cancel, ← map_mul, hxy, map_one]
  · rw [fromCols_map, Matrix.map_zero f (map_zero f), Matrix.map_one f (map_zero f) (map_one f),
      fromCols_mul_fromRows, Matrix.zero_mul, zero_add, Matrix.one_mul]

theorem inv [IsStablyFiniteRing S] (hx : Outputs f A p q x) (hxy : x * y = 1) :
    Outputs f (fromBlocks A q (-p) 0) (fromCols 0 1) (fromRows 0 1) y :=
  hx.inv_of_unit (IsUnit.of_mul_eq_one _ hxy) hxy

/-- If the bordered matrix factors through a smaller size the output
is exactly zero, also for matrix-valued substitutions. -/
theorem eq_zero [IsStablyFiniteRing S] [Nontrivial S] (hx : Outputs f A p q x)
    (hn : ¬ Full (fromBlocks A q (-p) 0)) : x = 0 := by
  obtain ⟨hu, v, hv, he⟩ := hx
  have hz := schur_zero_of_not_full f hu hv hn
  rw [Matrix.map_zero _ (map_zero f), Matrix.map_neg _ (map_neg f), Matrix.neg_mul,
    he] at hz
  exact cell.injective ((neg_eq_zero.mp hz.symm).trans (map_zero cell).symm)

end Outputs
end FreeCenter
