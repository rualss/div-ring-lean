module

public import FreeCenter.Division
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Full matrices, embeddings in division rings, and the block test
(`rem:full`, lines 284–290). All ranks here use row vectors on the left. -/

@[expose] public section

namespace FreeCenter

variable {R S D : Type*} [Ring R] [Ring S] [DivisionRing D]
  {n m : Type} [Fintype n] [Fintype m]

/-- A square matrix is full if no rectangular factorization reduces its size.
Finite index types allow block decompositions without reindexing sums. -/
def Full (A : Matrix n n R) : Prop :=
  ∀ (m : Type) [Fintype m] (B : Matrix n m R) (C : Matrix m n R),
    B * C = A → Fintype.card n ≤ Fintype.card m

/-- The matrix inversion condition in `rem:full`. -/
def InvertsFull (i : R →+* S) : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n R),
    Full A → IsUnit (A.map i)

/-- The data needed for the full-matrix version of universal fractions in
§3. Existence for each of the free products in `base:cohn` requires proof. -/
structure FullFraction (i : R →+* D) : Prop where
  injective : Function.Injective i
  generates : Subfield.closure (Set.range i) = ⊤
  inverts : InvertsFull i

theorem Full.of_map (i : R →+* S) {A : Matrix n n R} (h : Full (A.map i)) : Full A := by
  intro m _ B C he
  apply h m (B.map i) (C.map i)
  rw [← Matrix.map_mul, he]

theorem Full.map_equiv (e : R ≃+* S) {A : Matrix n n R} (h : Full A) :
    Full (A.map e) := by
  apply Full.of_map e.symm.toRingHom
  have he : (A.map e).map e.symm.toRingHom = A := by
    ext a b
    exact e.symm_apply_apply _
  rwa [he]

variable [DecidableEq n]

/-- If a square product is invertible, its inner dimension is at least
the outer one. This proof works for arbitrary rings with the rank condition. -/
theorem card_le_of_unit_product [RankCondition R] {B : Matrix n m R} {C : Matrix m n R}
    (h : IsUnit (B * C)) : Fintype.card n ≤ Fintype.card m := by
  apply card_le_of_surjective R C.vecMulLinear
  intro y
  let L : Matrix n n R := ↑h.unit⁻¹
  have hL : L * (B * C) = 1 := h.unit.inv_mul
  refine ⟨Matrix.vecMul y (L * B), ?_⟩
  rw [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, Matrix.mul_assoc, hL, Matrix.vecMul_one]

theorem Full.of_unit [RankCondition R] {A : Matrix n n R} (h : IsUnit A) : Full A := by
  rintro m _ B C rfl
  exact card_le_of_unit_product h

theorem Full.of_unit_map [RankCondition S] (i : R →+* S) {A : Matrix n n R}
    (h : IsUnit (A.map i)) : Full A := Full.of_map i (Full.of_unit h)

/-- Fullness is detected exactly by invertibility over the given fractions. -/
theorem FullFraction.isUnit_iff {i : R →+* D} (h : FullFraction i) (A : Matrix n n R) :
    IsUnit (A.map i) ↔ Full A := ⟨Full.of_unit_map i, h.inverts n A⟩

/-- Surjectivity on left row vectors gives a left inverse, hence a two-sided
inverse over a stably finite ring. -/
theorem unit_of_surjective_rows {n : Type*} [Fintype n] [DecidableEq n] [IsStablyFiniteRing R] {A : Matrix n n R}
    (h : Function.Surjective A.vecMulLinear) : IsUnit A := by
  choose v hv using fun a : n => h ((1 : Matrix n n R).row a)
  have he : Matrix.of v * A = 1 := by
    ext a b
    exact congrFun (hv a) b
  exact IsUnit.of_mul_eq_one _ ((mul_eq_one_comm).mp he)

/-- In particular, injectivity on row vectors suffices over a division ring. -/
theorem unit_of_injective_rows {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n D}
    (h : Function.Injective A.vecMulLinear) : IsUnit A :=
  unit_of_surjective_rows (LinearMap.surjective_of_injective h)

/-- The block substitution test in `rem:full`, lines 288–290. The block
size d is nonzero. The rank hypothesis uses the flattened nd by nd matrix
over an arbitrary division ring, in the correct module convention. -/
theorem Full.of_block_rank {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (i : R →+* Matrix d d D) {A : Matrix n n R}
    (hr : Module.finrank D (LinearMap.range
      (Matrix.comp n n d d D (A.map i)).vecMulLinear) = Fintype.card n * Fintype.card d) :
    Full A := by
  apply Full.of_unit_map i
  rw [← Matrix.isUnit_comp_iff]
  apply unit_of_surjective_rows
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [hr, Module.finrank_pi, Fintype.card_prod]

/-- Necessity in the extension criterion. -/
theorem FullFraction.inverts_of_extension {i : R →+* D} (h : FullFraction i)
    {j : R →+* S} (f : D →+* S) (hf : f.comp i = j) : InvertsFull j := by
  subst j
  intro n _ _ A ha
  exact (h.inverts n A ha).map f.mapMatrix

end FreeCenter
