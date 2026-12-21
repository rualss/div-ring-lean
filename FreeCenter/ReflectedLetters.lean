module

public import FreeCenter.EvenLetters

/-! Block specialization in steps 1 and 2 of `lem:reflect`, lines 452–467.
We use the regular two-component representation of the grading. -/

@[expose] public section

namespace FreeCenter

open LetterRing

variable {k A B D ι : Type*} [Field k] [DivisionRing A] [DivisionRing B] [DivisionRing D]
  [Algebra k A] [Algebra k B] [Algebra k D]

namespace Blocks

open Matrix

def symmetric (x y : D) : Grading.Block D :=
  fromBlocks (cell x) (cell y) (cell y) (cell x)

theorem symmetric_add (x y z t : D) :
    symmetric x y + symmetric z t = symmetric (x+z) (y+t) := by
  simp only [symmetric, fromBlocks_add, map_add]

theorem symmetric_mul (x y z t : D) :
    symmetric x y * symmetric z t = symmetric (x*z+y*t) (x*t+y*z) := by
  simp only [symmetric, fromBlocks_multiply, map_add, map_mul, add_comm]

theorem symmetric_diag (x : D) : symmetric x 0 = diag x x := by
  simp only [symmetric, map_zero, diag, tri]

/-- The diagonal entries are the even part, both off-diagonal entries
the odd part. All coefficients are then sent into the target division ring. -/
def regular (G : Grading B) (hk : ∀ a : k, G.Even (algebraMap k B a))
    (i : B →ₐ[k] D) : B →ₐ[k] Grading.Block D where
  toFun x := symmetric (i (x - G.proj x)) (i (G.proj x))
  map_zero' := by simp only [map_zero, sub_zero, symmetric_diag]; exact tri_zero
  map_one' := by simp only [G.one, sub_zero, map_one, map_zero, symmetric_diag]; exact tri_one
  map_add' x y := by rw [map_add, ← sub_add_sub_comm, map_add, map_add, symmetric_add]
  map_mul' x y := by
    have e : x*y - G.proj (x*y) = (x - G.proj x)*(y - G.proj y) + G.proj x * G.proj y := by
      rw [G.mul]
      simp only [mul_sub, sub_mul]
      abel
    rw [e, G.mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul, symmetric_mul]
  commutes' r := by
    rw [show G.proj _ = 0 from hk r, sub_zero, map_zero, i.commutes, symmetric_diag, diag_scalar]

theorem regular_even (G : Grading B) (hk : ∀ a : k, G.Even (algebraMap k B a))
    (i : B →ₐ[k] D) {x : B} (hx : G.Even x) : regular G hk i x = diag (i x) (i x) := by
  change symmetric (i (x - G.proj x)) (i (G.proj x)) = _
  rw [hx, sub_zero, map_zero, symmetric_diag]

theorem regular_odd (G : Grading B) (hk : ∀ a : k, G.Even (algebraMap k B a))
    (i : B →ₐ[k] D) {x : B} (hx : G.Odd x) : regular G hk i x = symmetric 0 (i x) := by
  change symmetric (i (x - G.proj x)) (i (G.proj x)) = _
  rw [hx, sub_self, map_zero]

theorem odd_sandwich (a b x y : D) :
    symmetric 0 a * diag x y * symmetric 0 b = diag (a*y*b) (a*x*b) := by
  simp only [symmetric, diag, tri, fromBlocks_multiply, map_zero, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, map_mul]

end Blocks

namespace FreeLetters

/-- Two families in one block column. The second may be adjusted by
arbitrary invertible affine changes of its separate letters. -/
theorem affine_second {i : B →ₐ[k] D} {x y : ι → D} (h : FreeLetters i (Sum.elim x y))
    (a b d : ι → B) (ha : ∀ l, a l ≠ 0) (hb : ∀ l, b l ≠ 0) :
    FreeLetters i (Sum.elim x (fun l => i (a l) * y l * i (b l) + i (d l))) := by
  have he := h.affine (Sum.elim (fun _ => 1) a) (Sum.elim (fun _ => 1) b)
    (Sum.elim (fun _ => 0) d) (by rintro (_ | l); exact one_ne_zero; exact ha l)
      (by rintro (_ | l); exact one_ne_zero; exact hb l)
  convert he using 1
  funext l
  cases l <;> simp

/-- A common specialization certifies simultaneous freeness of X and
an affine expression in its reflection. This single lemma handles both
the prescribed rows and the reserve, with arbitrary index sets. -/
theorem reflected {i : B →ₐ[k] D} {x : ι → D} (hx : FreeLetters i x)
    (G : Grading B) (hk : ∀ t : k, G.Even (algebraMap k B t))
    (f : A →ₐ[k] B) (hf : ∀ a, G.Even (f a))
    (a b d : ι → B) (ha : ∀ l, G.Odd (a l)) (hb : ∀ l, G.Odd (b l)) (hd : ∀ l, G.Even (d l))
    (ha' : ∀ l, a l ≠ 0) (hb' : ∀ l, b l ≠ 0) :
    FreeLetters (i.comp f) (Sum.elim x (fun l => i (a l) * x l * i (b l) + i (d l))) := by
  let c := freeCoeff k B (ι ⊕ ι)
  let u := freeVar k B (ι ⊕ ι) ∘ Sum.inl
  let v := freeVar k B (ι ⊕ ι) ∘ Sum.inr
  have h₀ : FreeLetters c (Sum.elim u v) := by
    convert freeVar_free k B (ι ⊕ ι) using 1
    funext l; cases l <;> rfl
  have h₁ : FreeLetters c (Sum.elim v u) := by
    convert h₀.reindex (Equiv.sumComm ι ι) (Equiv.sumComm ι ι).injective using 1
    funext l; cases l <;> rfl
  let r := Blocks.regular G hk c
  let t (j) := Blocks.diag (u j) (v j)
  let g := eval r t
  let p := (coeff k B ι).comp f
  let z := letter k B ι
  let q := Sum.elim z (fun l => coeff k B ι (a l) * z l * coeff k B ι (b l) + coeff k B ι (d l))
  have test : InvertsFull (g.toRingHom.comp (eval p q).toRingHom) := by
    apply Blocks.diag_inverts ((h₀.affine_second a b d ha' hb').mono f)
      ((h₁.affine_second a b d ha' hb').mono f)
    · intro w
      change g (eval p q _) = _
      rw [eval_coeff, show g (p w) = r (f w) from eval_coeff _ _ _, Blocks.regular_even G hk c (hf w)]
      rfl
    · rintro (l | l)
      · change g (eval p q _) = _
        rw [eval_letter]
        exact eval_letter r t l
      · change g (eval p q _) = _
        rw [eval_letter]
        change g (coeff k B ι (a l) * z l * coeff k B ι (b l) + coeff k B ι (d l)) = _
        simp only [g, z, t, r, map_add, map_mul, eval_coeff, eval_letter,
          Blocks.regular_odd G hk c (ha l), Blocks.regular_odd G hk c (hb l),
          Blocks.regular_even G hk c (hd l), Blocks.odd_sandwich, Blocks.diag_add]
        rfl
  have h := hx.specialize p q g.toRingHom test
  have hcoeff : (eval i x).comp p = i.comp f := AlgHom.ext fun w => eval_coeff i x (f w)
  rw [hcoeff] at h
  convert h using 1
  funext l
  cases l <;> simp [q, z]

end FreeLetters
end FreeCenter
