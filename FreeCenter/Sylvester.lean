module

public import FreeCenter.Universal

/-! The Sylvester inequality and full triangular matrices. This is the
first step in constructing full-matrix fractions for `base:cohn`. -/

@[expose] public section

namespace FreeCenter

open Matrix

variable {R : Type*} [Ring R] {n m k : Type} [Fintype n] [Fintype m] [Fintype k]

/-- A finite matrix factors through p, and q columns generate its right
kernel, with at most as many total generators as input coordinates.
The property is used as an explicit intermediate hypothesis. -/
def RankSplit (R : Type*) [Ring R] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (A : Matrix m n R),
  ∃ (p q : Type) (_ : Fintype p) (_ : Fintype q),
    Fintype.card p + Fintype.card q ≤ Fintype.card n ∧
    (∃ (B : Matrix m p R) (C : Matrix p n R), B * C = A) ∧
    ∃ Z : Matrix n q R, ∀ v : n → R, A.mulVec v = 0 → ∃ w : q → R, Z.mulVec w = v

/-- Zero products obey the Sylvester rank inequality. The right matrix
may have an arbitrary universe and infinitely many columns. -/
theorem RankSplit.sylvester (h : RankSplit R) {X : Type*} {A : Matrix m n R}
    {B : Matrix n X R} (he : A * B = 0) :
    ∃ (p q : Type) (_ : Fintype p) (_ : Fintype q),
      Fintype.card p + Fintype.card q ≤ Fintype.card n ∧
      (∃ (L : Matrix m p R) (M : Matrix p n R), L * M = A) ∧
      ∃ (Z : Matrix n q R) (W : Matrix q X R), Z * W = B := by
  obtain ⟨p, q, _, _, hpq, ha, Z, hz⟩ := h m n A
  have hc (x : X) : A.mulVec (B.col x) = 0 := by
    funext a
    exact congrArg (fun U : Matrix m X R => U a x) he
  choose v hv using fun x => hz _ (hc x)
  refine ⟨p, q, inferInstance, inferInstance, hpq, ha, Z, Matrix.of (fun a x => v x a), ?_⟩
  ext a x
  exact congrFun (hv x) a

omit [Fintype m] [Fintype k] in
/-- The projections of a rectangular factorization onto a given set of rows. -/
theorem rows_factor {X : Type*} (L : Matrix (m ⊕ k) n R) (C : Matrix n X R) :
    (L * C).toRows₁ = L.toRows₁ * C ∧ (L * C).toRows₂ = L.toRows₂ * C := by
  rw [← fromRows_toRows L, fromRows_mul]
  exact ⟨rfl, rfl⟩

omit [Fintype m] [Fintype k] in
theorem cols_factor {X : Type*} (L : Matrix X n R) (C : Matrix n (m ⊕ k) R) :
    (L * C).toCols₁ = L * C.toCols₁ ∧ (L * C).toCols₂ = L * C.toCols₂ := by
  rw [← fromCols_toCols C, mul_fromCols]
  exact ⟨rfl, rfl⟩

/-- Fullness of upper block triangular matrices. -/
theorem Full.upper (h : RankSplit R) {A : Matrix n n R} {E : Matrix m m R}
    (hA : Full A) (B : Matrix n m R) (hE : Full E) : Full (fromBlocks A B 0 E) := by
  intro l _ X Y he
  rw [← fromRows_toRows X, ← fromCols_toCols Y, fromRows_mul_fromCols, fromBlocks_inj] at he
  obtain ⟨ha, _, hz, he⟩ := he
  obtain ⟨p, q, _, _, hpq, ⟨L, M, hl⟩, Z, W, hw⟩ := h.sylvester hz
  have h₁ := hA q (X.toRows₁ * Z) W (by rw [Matrix.mul_assoc, hw, ha])
  have h₂ := hE p L (M * Y.toCols₂) (by rw [← Matrix.mul_assoc, hl, he])
  rw [Fintype.card_sum]
  omega

/-- Fullness is unchanged by reindexing both axes. -/
theorem Full.reindex {A : Matrix n n R} (ha : Full A) (e : m ≃ n) :
    Full (A.submatrix e e) := by
  intro l _ X Y he
  rw [Fintype.card_congr e]
  apply ha l (X.submatrix e.symm id) (Y.submatrix id e.symm)
  rw [← Matrix.submatrix_mul X Y _ id _ Function.bijective_id, he, Matrix.submatrix_submatrix]
  simp

/-- If the left part of a row of blocks already needs r columns in
every factorization, a relation [A,−B] [X;Y] = 0 bounds the joint row
span of X and Y. -/
theorem RankSplit.merge (h : RankSplit R) {X : Type*} (A : Matrix n m R)
    (B : Matrix n k R) (C : Matrix m X R) (E : Matrix k X R)
    (he : A * C = B * E) (r : ℕ)
    (ha : ∀ (p : Type) [Fintype p] (L : Matrix n p R) (M : Matrix p m R),
      L * M = A → r ≤ Fintype.card p) :
    ∃ (q : Type) (_ : Fintype q) (W : Matrix q X R),
      r + Fintype.card q ≤ Fintype.card m + Fintype.card k ∧
      (∃ Z : Matrix m q R, Z * W = C) ∧ (∃ Z : Matrix k q R, Z * W = E) := by
  have hz : fromCols A (-B) * fromRows C E = 0 := by
    rw [fromCols_mul_fromRows, Matrix.neg_mul, he, add_neg_cancel]
  obtain ⟨p, q, _, _, hpq, ⟨L, M, hl⟩, Z, W, hw⟩ := h.sylvester hz
  have hr := ha p L M.toCols₁ (by rw [← (cols_factor L M).1, hl]; rfl)
  rw [Fintype.card_sum] at hpq
  exact ⟨q, inferInstance, W, by omega, ⟨Z.toRows₁, by rw [← (rows_factor Z W).1, hw]; rfl⟩,
    ⟨Z.toRows₂, by rw [← (rows_factor Z W).2, hw]; rfl⟩⟩

end FreeCenter
