module

public import FreeCenter.FreeRatios

/-! Regular permutation matrices and the diagonal test in `lem:params`
(lines 604–614), for noncommutative coefficients. -/

@[expose] public section

namespace FreeCenter.DiagonalTest

open Matrix LetterRing

noncomputable section

variable {G D : Type*} [Fintype G] [DecidableEq G] [DivisionRing D]

/-- Assemble a family of square matrices as a matrix of diagonal blocks. -/
def blocks {n : Type} (A : G → Matrix n n D) : Matrix n n (Matrix G G D) :=
  Matrix.of fun i j => Matrix.diagonal (fun g => A g i j)

theorem blocks_mul {n : Type} [Fintype n] (A B : G → Matrix n n D) :
    blocks A * blocks B = blocks (fun g => A g * B g) := by
  ext i j x y
  simp only [blocks, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, diagonal_mul_diagonal,
    diagonal_apply]
  by_cases h : x = y <;> simp [h]

omit [Fintype G] in
theorem blocks_one {n : Type} [DecidableEq n] : blocks (fun _ : G => (1 : Matrix n n D)) = 1 := by
  ext i j x y
  simp only [blocks, Matrix.of_apply, diagonal_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem blocks_unit {n : Type} [Fintype n] [DecidableEq n]
    (A : G → Matrix n n D) (h : ∀ g, IsUnit (A g)) : IsUnit (blocks A) := by
  let B := fun g => (↑(h g).unit⁻¹ : Matrix n n D)
  refine ⟨⟨blocks A, blocks B, ?_, ?_⟩, rfl⟩
  · rw [blocks_mul, show (fun g => A g * B g) = (fun _ => 1) from funext (fun g =>
      (h g).unit.mul_inv), blocks_one]
  · rw [blocks_mul, show (fun g => B g * A g) = (fun _ => 1) from funext (fun g =>
      (h g).unit.inv_mul), blocks_one]

theorem eval_inverts {k A ι : Type*} [Field k] [DivisionRing A] [Algebra k A] [Algebra k D]
    (i : A →ₐ[k] D) (x : ι → G → D) (h : ∀ g, FreeLetters i (fun j => x j g)) :
    InvertsFull (eval ((Matrix.scalarAlgHom G k).comp i) (fun j => diagonal (x j))).toRingHom := by
  let e := eval ((Matrix.scalarAlgHom G k).comp i) (fun j => diagonal (x j))
  let v (g) := eval i (fun j => x j g)
  have he (p) : e p = diagonal (fun g => v g p) := by
    induction p using LetterRing.induction with
    | const a => simp only [e, v, eval_coeff]; rfl
    | var l => simp only [e, v, eval_letter]
    | add a b ha hb => simp only [map_add, ha, hb, diagonal_add]
    | mul a b ha hb => simp only [map_mul, ha, hb, diagonal_mul_diagonal]
  intro n _ _ M hM
  have hm : M.map e.toRingHom = blocks (fun g => M.map (v g)) :=
    Matrix.ext fun a b => he (M a b)
  rw [hm]
  exact blocks_unit _ (fun g => (h g).inverts n M hM)

/-- A diagonal matrix of units. -/
def diagUnit (u : G → Dˣ) : (Matrix G G D)ˣ where
  val := diagonal fun g => u g
  inv := diagonal fun g => ↑(u g)⁻¹
  val_inv := by rw [diagonal_mul_diagonal]; simp only [Units.mul_inv, diagonal_one]
  inv_val := by rw [diagonal_mul_diagonal]; simp only [Units.inv_mul, diagonal_one]

variable [Group G]

/-- Left regular permutation representation, with row x supported at
column g⁻¹x. -/
def perm (D : Type*) [DivisionRing D] : G →* Matrix G G D where
  toFun g := Matrix.of fun x y => if y = g⁻¹*x then 1 else 0
  map_one' := by ext x y; simp [Matrix.one_apply, eq_comm]
  map_mul' g h := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, one_mul, _root_.mul_inv_rev,
      mul_assoc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

def permUnit (D : Type*) [DivisionRing D] : G →* (Matrix G G D)ˣ := (perm D).toHomUnits

theorem perm_diag (g : G) (v : G → D) :
    perm D g * diagonal v = diagonal (fun x => v (g⁻¹*x)) * perm D g := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (if y = g⁻¹*x then (1 : D) else 0) * v y =
    v (g⁻¹*x) * (if y = g⁻¹*x then 1 else 0)
  by_cases h : y = g⁻¹*x <;> simp [h]

/-- The diagonal coefficient of H P_g H⁻¹ before its remaining
permutation matrix. -/
def ratio (u : G → Dˣ) (g x : G) : Dˣ := u x * (u (g⁻¹*x))⁻¹

theorem twisted_perm (u : G → Dˣ) (g : G) :
    MulAut.conj (diagUnit u) (permUnit D g) = diagUnit (ratio u g) * permUnit D g := by
  apply Units.ext
  change diagonal (fun x => (u x : D)) * perm D g * diagonal (fun x => (↑(u x)⁻¹ : D)) =
    diagonal (fun x => (ratio u g x : D)) * perm D g
  rw [Matrix.mul_assoc, perm_diag, ← Matrix.mul_assoc, diagonal_mul_diagonal]
  rfl

/-- The common permutation cancels. This proves the displayed
position-wise formula at lines 608–611. -/
theorem difference (u v : G → Dˣ) (g : G) :
    (↑(MulAut.conj (diagUnit u) (permUnit D g) *
      (MulAut.conj (diagUnit v) (permUnit D g))⁻¹) : Matrix G G D) =
      diagonal (fun x => (ratio u g x : D) * (ratio v g x : D)⁻¹) := by
  rw [twisted_perm, twisted_perm, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  change diagonal (fun x => (ratio u g x : D)) * diagonal (fun x => (↑(ratio v g x)⁻¹ : D)) = _
  simp only [diagonal_mul_diagonal, Units.val_inv_eq_inv_val]

end
end FreeCenter.DiagonalTest
