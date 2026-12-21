module

public import FreeCenter.Sylvester

/-! Extracting a division ring from a nonzero representation inverting
all full matrices (`base:cohn`). The ambient endomorphism ring may fail
to be stably finite. The *original* full leading block forces both factors
of that block to become units. -/

@[expose] public section

namespace FreeCenter

open Matrix

variable {R S : Type*} [Ring R] [Ring S] {n : Type} [Fintype n]

theorem Full.left_factor {A B : Matrix n n R} (ha : Full (A * B)) : Full A := by
  rintro m _ X Y he
  exact ha m X (Y * B) (by rw [← Matrix.mul_assoc, he])

theorem Full.right_factor {A B : Matrix n n R} (ha : Full (A * B)) : Full B := by
  rintro m _ X Y he
  exact ha m (A * X) Y (by rw [Matrix.mul_assoc, he])

/-- An extra row and column over a full square matrix. Any smaller
factorization must go through exactly the original size. -/
theorem Full.factor_border {A : Matrix n n R} (ha : Full A)
    {B : Matrix n Unit R} {C : Matrix Unit n R} {E : Matrix Unit Unit R}
    (hn : ¬ Full (fromBlocks A B C E)) :
    ∃ (X Y : Matrix n n R) (Z : Matrix n Unit R) (T : Matrix Unit n R),
      Full X ∧ X * Y = A ∧ X * Z = B ∧ T * Y = C ∧ T * Z = E := by
  classical
  unfold Full at hn
  push Not at hn
  obtain ⟨m, _, L, M, he, hm⟩ := hn
  have he' := he
  rw [← fromRows_toRows L, ← fromCols_toCols M, fromRows_mul_fromCols, fromBlocks_inj] at he'
  have hl := ha m _ _ he'.1
  rw [Fintype.card_sum, Fintype.card_unit] at hm
  let e := Fintype.equivOfCardEq (show Fintype.card n = Fintype.card m by omega)
  let L' := L.submatrix id e
  let M' := M.submatrix e id
  have h : L' * M' = fromBlocks A B C E := by
    rw [show L' = _ from rfl, show M' = _ from rfl, submatrix_mul_equiv, submatrix_id_id, he]
  rw [← fromRows_toRows L', ← fromCols_toCols M', fromRows_mul_fromCols, fromBlocks_inj] at h
  exact ⟨_, _, _, _, Full.left_factor (h.1.symm ▸ ha), h⟩

/-- A nonzero output with full denominator has a full border, also when
the representation lands in a ring without direct finiteness. -/
theorem Outputs.full_border [DecidableEq n] {A : Matrix n n R} {p : Matrix Unit n R}
    {q : Matrix n Unit R} {f : R →+* S} {x : S} (ho : Outputs f A p q x)
    (hf : InvertsFull f) (ha : Full A) (hx : x ≠ 0) : Full (fromBlocks A q (-p) 0) := by
  by_contra hn
  obtain ⟨_, v, hv, he⟩ := ho
  obtain ⟨X, Y, Z, T, hX, h₁, h₂, h₃, h₄⟩ := ha.factor_border hn
  have hu := hf n X hX
  have hV : X.map f * (Y.map f * v) = X.map f * Z.map f := by
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, h₁, h₂, hv]
  let L : Matrix n n S := ↑hu.unit⁻¹
  have hL : L * X.map f = 1 := hu.unit.inv_mul
  have hz : Y.map f * v = Z.map f := by
    have := congrArg (fun M => L * M) hV
    simpa only [← Matrix.mul_assoc, hL, Matrix.one_mul] using this
  have hE : (-p).map f * v = 0 := by
    rw [← h₃, Matrix.map_mul, Matrix.mul_assoc, hz, ← Matrix.map_mul, h₄,
      Matrix.map_zero f (map_zero f)]
  rw [Matrix.map_neg _ (map_neg f), Matrix.neg_mul, he, neg_eq_zero] at hE
  exact hx (cell.injective (hE.trans (map_zero cell).symm))

variable [Nontrivial R]

/-- The subring of linear representations with full denominator. -/
def rationalImage (h : RankSplit R) (f : R →+* S) : Subring S where
  carrier := {x | ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (A : Matrix n n R)
    (p : Matrix Unit n R) (q : Matrix n Unit R), Full A ∧ Outputs f A p q x}
  zero_mem' := by
    refine ⟨Unit, inferInstance, inferInstance, 1, cell 0, 1, ?_, ?_⟩
    · exact (map_one cell : cell (1 : R) = 1) ▸ Full.scalar one_ne_zero
    · simpa only [map_zero] using Outputs.scalar f 0
  one_mem' := by
    refine ⟨Unit, inferInstance, inferInstance, 1, cell 1, 1, ?_, ?_⟩
    · exact (map_one cell : cell (1 : R) = 1) ▸ Full.scalar one_ne_zero
    · simpa only [map_one] using Outputs.scalar f 1
  add_mem' := by
    rintro x y ⟨n, _, _, A, p, q, ha, hx⟩ ⟨m, _, _, B, r, s, hb, hy⟩
    exact ⟨n ⊕ m, inferInstance, inferInstance, _, _, _, ha.upper h 0 hb, hx.add hy⟩
  neg_mem' := by
    rintro x ⟨n, _, _, A, p, q, ha, hx⟩
    exact ⟨n, inferInstance, inferInstance, _, _, _, ha, hx.neg⟩
  mul_mem' := by
    rintro x y ⟨n, _, _, A, p, q, ha, hx⟩ ⟨m, _, _, B, r, s, hb, hy⟩
    exact ⟨n ⊕ m, inferInstance, inferInstance, _, _, _, ha.upper h (-(q * r)) hb, hx.mul hy⟩

variable (h : RankSplit R) (f : R →+* S)

theorem mem_rationalImage (a : R) : f a ∈ rationalImage h f := by
  refine ⟨Unit, inferInstance, inferInstance, 1, _, _, ?_, Outputs.scalar f a⟩
  exact (map_one cell : cell (1 : R) = 1) ▸ Full.scalar one_ne_zero

/-- Every nonzero element represented by a full denominator has its
inverse in the same subring. -/
theorem rationalImage_divides (hf : InvertsFull f) (x : rationalImage h f) :
    IsUnit x ∨ x = 0 := by
  by_cases hn : (x : S) = 0
  · exact Or.inr (Subtype.ext hn)
  left
  obtain ⟨n, _, _, A, p, q, ha, hx⟩ := x.prop
  have hb := hx.full_border hf ha hn
  have hu := hx.border.mp (hf _ _ hb)
  have he : (x : S) * (↑hu.unit⁻¹ : S) = 1 := hu.unit.mul_inv
  let y : rationalImage h f := ⟨↑hu.unit⁻¹, n ⊕ Unit, inferInstance, inferInstance, _, _, _,
    hb, hx.inv_of_unit hu he⟩
  exact ⟨⟨x, y, Subtype.ext he, Subtype.ext hu.unit.inv_mul⟩, rfl⟩

/-- Every entry of every required matrix inverse belongs to the image. -/
theorem rationalImage_inv_entry [DecidableEq n] {A : Matrix n n R} (ha : Full A)
    {Y : Matrix n n S} (hy : A.map f * Y = 1) (hu : IsUnit (A.map f)) (a b : n) :
    Y a b ∈ rationalImage h f := by
  refine ⟨n, inferInstance, inferInstance, A, Matrix.single () a 1, Matrix.single b () 1,
    ha, hu, Matrix.of (fun i (_ : Unit) => Y i b), ?_, ?_⟩
  · ext i j
    rw [Matrix.map_single, map_one, Matrix.single_apply]
    have hx : (A.map f * Y) i b = (1 : Matrix n n S) i b := by rw [hy]
    change (A.map f * Y) i b = _
    rw [hx, Matrix.one_apply]
    simp only [Subsingleton.elim () j, and_true, eq_comm]
  · ext i j
    rw [Matrix.map_single, map_one, Matrix.mul_apply]
    change _ = Y a b
    simp [Matrix.single_apply]

/-- Restricting the representation to the rational image still inverts
every full matrix. -/
theorem rationalImage_inverts (hf : InvertsFull f) :
    InvertsFull (f.codRestrict (rationalImage h f) (mem_rationalImage h f)) := by
  intro n _ _ A ha
  let T := rationalImage h f
  let g := f.codRestrict T (mem_rationalImage h f)
  have hu := hf n A ha
  let Y : Matrix n n S := ↑hu.unit⁻¹
  have hr : A.map f * Y = 1 := hu.unit.mul_inv
  have hl : Y * A.map f = 1 := hu.unit.inv_mul
  let Z : Matrix n n T := Matrix.of fun a b => ⟨Y a b, rationalImage_inv_entry h f ha hr hu a b⟩
  have hz : Z.map T.subtype = Y := rfl
  have hg : (A.map g).map T.subtype = A.map f := rfl
  refine ⟨⟨A.map g, Z, ?_, ?_⟩, rfl⟩
  · apply Matrix.map_injective T.subtype_injective
    dsimp only
    rw [Matrix.map_mul, hz, hg, hr, Matrix.map_one _ (map_zero _) (map_one _)]
  · apply Matrix.map_injective T.subtype_injective
    dsimp only
    rw [Matrix.map_mul, hz, hg, hl, Matrix.map_one _ (map_zero _) (map_one _)]

end FreeCenter
