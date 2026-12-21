module

public import FreeCenter.Full

/-! Block elimination and rank-deficient factorizations for `rem:full`.
In the noncommutative setting keep the order of every product fixed. -/

@[expose] public section

namespace FreeCenter

open Matrix

variable {R S : Type*} [Ring R] [Ring S] {n m : Type} [Fintype n] [Fintype m]
  [DecidableEq n] [DecidableEq m]

/-- An upper triangular block matrix with unit diagonal is a unit.
No finiteness assumption on the coefficient ring is needed. -/
theorem unit_upper {A : Matrix n n R} {E : Matrix m m R}
    (hA : IsUnit A) (B : Matrix n m R) (hE : IsUnit E) :
    IsUnit (fromBlocks A B 0 E) := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨e, rfl⟩ := hE
  let L : Matrix n n R := ↑a⁻¹
  let M : Matrix m m R := ↑e⁻¹
  refine ⟨⟨fromBlocks ↑a B 0 ↑e, fromBlocks L (-(L * B * M)) 0 M, ?_, ?_⟩, rfl⟩
  · rw [fromBlocks_multiply, Matrix.mul_zero, add_zero, show (a : Matrix n n R) * L = 1 from
      a.mul_inv, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a.mul_inv,
      Matrix.one_mul, neg_add_cancel, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      Matrix.zero_mul, zero_add, show (e : Matrix m m R) * M = 1 from e.mul_inv, fromBlocks_one]
  · rw [fromBlocks_multiply, Matrix.mul_zero, add_zero, show L * (a : Matrix n n R) = 1 from
      a.inv_mul, Matrix.neg_mul, Matrix.mul_assoc _ M, show M * (e : Matrix m m R) = 1 from
      e.inv_mul, Matrix.mul_one, add_neg_cancel, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      Matrix.zero_mul, zero_add, fromBlocks_one]

/-- The noncommutative lower triangular calculation. -/
theorem unit_lower {A : Matrix n n R} {E : Matrix m m R}
    (hA : IsUnit A) (C : Matrix m n R) (hE : IsUnit E) :
    IsUnit (fromBlocks A 0 C E) := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨e, rfl⟩ := hE
  refine ⟨⟨fromBlocks ↑a 0 C ↑e,
    fromBlocks ↑a⁻¹ 0 (-((↑e⁻¹ : Matrix m m R) * C * (↑a⁻¹ : Matrix n n R))) ↑e⁻¹, ?_, ?_⟩, rfl⟩
  · rw [fromBlocks_multiply, Matrix.zero_mul, add_zero, a.mul_inv, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      e.mul_inv, Matrix.one_mul, add_neg_cancel, Matrix.mul_zero, zero_add, fromBlocks_one]
  · rw [fromBlocks_multiply, Matrix.zero_mul, add_zero, a.inv_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_assoc _ (↑a⁻¹ : Matrix n n R),
      a.inv_mul, Matrix.mul_one, neg_add_cancel, Matrix.mul_zero, zero_add, e.inv_mul, fromBlocks_one]

/-- Extract the inverse of the lower block. The top block is assumed
invertible, which avoids a direct finiteness hypothesis on the ambient ring. -/
theorem unit_lower_right {A : Matrix n n R} {C : Matrix m n R} {E : Matrix m m R}
    (hA : IsUnit A) (h : IsUnit (fromBlocks A 0 C E)) : IsUnit E := by
  let X : Matrix (n ⊕ m) (n ⊕ m) R := ↑h.unit⁻¹
  have he : X * fromBlocks A 0 C E = 1 := h.unit.inv_mul
  have hf : fromBlocks A 0 C E * X = 1 := h.unit.mul_inv
  rw [← fromBlocks_toBlocks X, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at he hf
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at he hf
  have hz : X.toBlocks₁₂ = 0 := by
    have hu : (↑hA.unit⁻¹ : Matrix n n R) * A = 1 := hA.unit.inv_mul
    rw [← Matrix.one_mul X.toBlocks₁₂, ← hu, Matrix.mul_assoc, hf.2.1, Matrix.mul_zero]
  have h₂ := hf.2.2.2
  rw [hz, Matrix.mul_zero, zero_add] at h₂
  exact ⟨⟨E, X.toBlocks₂₂, h₂, he.2.2.2⟩, rfl⟩

/-- Schur elimination in `rem:full`. A *solution* AY = B names the product
A⁻¹B, so the lemma requires no total inverse operation on matrices. -/
theorem unit_schur_iff {A : Matrix n n R}
    {B Y : Matrix n m R} (C : Matrix m n R) (E : Matrix m m R)
    (hA : IsUnit A) (hY : A * Y = B) :
    IsUnit (fromBlocks A B C E) ↔ IsUnit (E - C * Y) := by
  let P := fromBlocks (1 : Matrix n n R) (-Y) 0 (1 : Matrix m m R)
  have hp : IsUnit P := unit_upper isUnit_one _ isUnit_one
  have he : fromBlocks A B C E * P = fromBlocks A 0 C (E - C * Y) := by
    unfold P
    rw [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg,
      hY, Matrix.mul_one, neg_add_cancel, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.mul_neg, Matrix.mul_one, add_comm, sub_eq_add_neg]
  constructor
  · intro h
    have hu := h.mul hp
    rw [he] at hu
    exact unit_lower_right hA hu
  · intro h
    apply hp.mul_right_iff.mp
    rw [he]
    exact unit_lower hA _ h

/-- A factorization without spare columns forces the Schur complement to
vanish. This also applies when S is a matrix ring. -/
theorem schur_zero_of_factor [IsStablyFiniteRing S] [Nontrivial S]
    {A : Matrix n n S} {B Y : Matrix n Unit S} {C : Matrix Unit n S} {E : Matrix Unit Unit S}
    (hA : IsUnit A) (hY : A * Y = B)
    {X : Matrix (n ⊕ Unit) m S} {Z : Matrix m (n ⊕ Unit) S}
    (hx : X * Z = fromBlocks A B C E) (hm : Fintype.card m ≤ Fintype.card n) :
    E = C * Y := by
  rw [← fromRows_toRows X, ← fromCols_toCols Z, fromRows_mul_fromCols, fromBlocks_inj] at hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
  have hc := le_antisymm (card_le_of_unit_product (h₁.symm ▸ hA)) hm
  let T : Matrix n n S := ↑hA.unit⁻¹
  have ht : A * T = 1 := hA.unit.mul_inv
  have hi : X.toRows₁ * (Z.toCols₁ * T) = 1 := by rw [← Matrix.mul_assoc, h₁, ht]
  have hi' := (Matrix.mul_eq_one_comm_of_card_eq n m S hc).mp hi
  have hz : Z.toCols₂ = Z.toCols₁ * Y := by
    calc
      _ = (Z.toCols₁ * T * X.toRows₁) * Z.toCols₂ := by rw [hi', Matrix.one_mul]
      _ = (Z.toCols₁ * T * X.toRows₁) * (Z.toCols₁ * Y) := by
        rw [Matrix.mul_assoc, h₂, Matrix.mul_assoc (Z.toCols₁ * T), ← Matrix.mul_assoc X.toRows₁,
          h₁, hY]
      _ = _ := by rw [hi', Matrix.one_mul]
  rw [← h₄, hz, ← Matrix.mul_assoc, h₃]

/-- The rank-deficient case of Schur elimination after any substitution
into a nontrivial stably finite ring. -/
theorem schur_zero_of_not_full [IsStablyFiniteRing S] [Nontrivial S]
    (j : R →+* S) {A : Matrix n n R} {B : Matrix n Unit R}
    {C : Matrix Unit n R} {E : Matrix Unit Unit R} {Y : Matrix n Unit S}
    (hA : IsUnit (A.map j)) (hY : A.map j * Y = B.map j)
    (hn : ¬ Full (fromBlocks A B C E)) : E.map j = C.map j * Y := by
  classical
  unfold Full at hn
  push Not at hn
  obtain ⟨m, _, X, Z, he, hm⟩ := hn
  have he' := congrArg (fun M => Matrix.map M j) he
  change (X * Z).map j = _ at he'
  rw [Matrix.map_mul, fromBlocks_map] at he'
  rw [Fintype.card_sum, Fintype.card_unit] at hm
  exact schur_zero_of_factor hA hY he' (by omega)

end FreeCenter
