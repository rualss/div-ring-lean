module

public import FreeCenter.FreePair

/-! Splitting one free letter into two (`lem:split`, lines 406–428). -/

@[expose] public section

namespace FreeCenter

open LetterRing Matrix

universe u v

variable {k : Type u} {A : Type v} {D ι : Type*} [Field k] [DivisionRing A] [DivisionRing D]
  [Algebra k A] [Algebra k D]

namespace Blocks

def diag (a b : D) : Grading.Block D := tri a 0 b

theorem diag_add (a b c d : D) : diag a b + diag c d = diag (a+c) (b+d) := by
  rw [diag, diag, tri_add, zero_add]
  rfl

theorem diag_mul (a b c d : D) : diag a b * diag c d = diag (a*c) (b*d) := by
  rw [diag, diag, tri_mul, mul_zero, zero_mul, zero_add]
  rfl

theorem diag_scalar (r : k) :
    diag (algebraMap k D r) (algebraMap k D r) = algebraMap k (Grading.Block D) r := by
  ext (a | a) (b | b) <;> simp [Matrix.algebraMap_matrix_apply, diag, tri, cell]

/-- Diagonal map with possibly different embeddings on the diagonal. -/
def diagonal (i j : A →ₐ[k] D) : A →ₐ[k] Grading.Block D where
  toFun a := diag (i a) (j a)
  map_zero' := by rw [map_zero, map_zero]; exact tri_zero
  map_one' := by rw [map_one, map_one]; exact tri_one
  map_add' x y := by rw [map_add, map_add, diag_add]
  map_mul' x y := by rw [map_mul, map_mul, diag_mul]
  commutes' r := by rw [i.commutes, j.commutes, diag_scalar]

/-- A diagonal specialization with each family free in its own copy
inverts every full matrix. -/
theorem diag_inverts {j : LetterRing k A ι →+* Grading.Block D}
    {a b : A →ₐ[k] D} {x y : ι → D} (h : FreeLetters a x) (h' : FreeLetters b y)
    (hc : ∀ t, j (coeff k A ι t) = diag (a t) (b t))
    (hl : ∀ l, j (letter k A ι l) = diag (x l) (y l)) : InvertsFull j := by
  apply tri_inverts h.inverts h'.inverts (fun _ => 0) j
  intro u
  change j u = diag (eval a x u) (eval b y u)
  induction u using LetterRing.induction with
  | const t => rw [hc, eval_coeff, eval_coeff]
  | var l => rw [hl, eval_letter, eval_letter]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, diag_add]
  | mul s t hs ht => rw [map_mul, map_mul, map_mul, hs, ht, diag_mul]

/-- The off-diagonal matrix with entries 1 and T. -/
def flip (T : D) : Grading.Block D :=
  fromBlocks (0 : Matrix Unit Unit D) 1 (cell T) 0

theorem flip_sq (T : D) : flip T * flip T = diag T T := by
  simp only [flip, diag, tri, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, zero_add, add_zero, map_zero]

theorem flip_sandwich (T a b : D) :
    flip T * diag a b * flip T = diag (b*T) (T*a) := by
  simp only [flip, diag, tri, fromBlocks_multiply, map_zero, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, zero_add, add_zero, map_mul]

end Blocks

/-- Two copies of A with the prescribed v of each copy free over the
other copy. The common subring in the amalgamation is F_k(v₀,v₁). -/
theorem split_copies {v : A} (hv : Transcendental k v) :
    ∃ (W : Type (max u v)) (_ : DivisionRing W) (_ : Algebra k W)
      (i j : A →ₐ[k] W), FreeLetters i (fun _ : Unit => j v) ∧
        FreeLetters j (fun _ : Unit => i v) := by
  let c := freeCoeff k A Unit
  let z := freeVar k A Unit ()
  have hv' := (free_singleton_iff k v).mpr hv
  have ht := hv'.join (freeVar_free k A Unit)
  let a := c.comp (Algebra.ofId k A)
  have he : FreeLetters a (pairLetters (c v) z) := FreeLetters.pair_of_sum ht
  obtain ⟨f, _, hf, _⟩ := he.embedding
  obtain ⟨g, _, hg, _⟩ := he.pair_swap.embedding
  obtain ⟨W, _, _, u, w, huw, _⟩ := Amalgam.amalgamate f g
  have h₀ : u (c v) = w z := by
    have e : u (f (freeVar k k Bool false)) = w (g (freeVar k k Bool false)) :=
      DFunLike.congr_fun huw _
    rw [hf, hg] at e
    exact e
  have h₁ : u z = w (c v) := by
    have e : u (f (freeVar k k Bool true)) = w (g (freeVar k k Bool true)) :=
      DFunLike.congr_fun huw _
    rw [hf, hg] at e
    exact e
  refine ⟨_, inferInstance, inferInstance, u.comp c, w.comp c, ?_, ?_⟩
  · simp only [AlgHom.comp_apply, ← h₁]
    exact (freeLetters_map_iff u c _).mpr (freeVar_free k A Unit)
  · simp only [AlgHom.comp_apply, h₀]
    exact (freeLetters_map_iff w c _).mpr (freeVar_free k A Unit)

open Blocks

/-- `lem:split`. An arbitrary free letter X over A and an arbitrary
transcendental v of A give the ordered free pair (X², XvX) over A. -/
theorem split_letter {a : A →ₐ[k] D} {X : D}
    (hx : FreeLetters a (fun _ : Unit => X)) {v : A} (hv : Transcendental k v) :
    FreeLetters a (pairLetters (X^2) (X * a v * X)) := by
  obtain ⟨W, _, _, i, j, hi, hj⟩ := split_copies hv
  let c := freeCoeff k W Unit
  let T := freeVar k W Unit ()
  have ht : FreeLetters c (fun _ : Unit => T) := by
    have e : (fun _ : Unit => T) = freeVar k W Unit := by funext l; cases l; rfl
    rw [e]
    exact freeVar_free _ _ _
  have h₀ := (FreeLetters.pair_of_sum (hi.join ht)).pair_swap.pair_mul_right
  have h₁ := (FreeLetters.pair_of_sum (hj.join ht)).pair_swap.pair_mul_left
  let f := eval (Blocks.diagonal (c.comp i) (c.comp j)) (fun _ : Unit => flip T)
  let l := letter k A Unit ()
  let y := pairLetters (l*l) (l * coeff k A Unit v * l)
  have test : InvertsFull (f.toRingHom.comp (eval (coeff k A Unit) y).toRingHom) := by
    refine diag_inverts h₀ h₁ ?_ ?_
    · intro t
      change f (eval _ _ _) = _
      rw [eval_coeff, show f (coeff k A Unit t) = _ from eval_coeff _ _ t]
      rfl
    · rintro (_ | _)
      · change f (eval _ _ _) = Blocks.diag T T
        rw [eval_letter]
        change f (l*l) = _
        rw [map_mul, show f l = flip T from eval_letter _ _ _, flip_sq]
      · change f (eval _ _ _) = Blocks.diag (c (j v)*T) (T*c (i v))
        rw [eval_letter]
        change f (l * coeff k A Unit v * l) = _
        rw [map_mul, map_mul, show f l = flip T from eval_letter _ _ _,
          show f (coeff k A Unit v) = Blocks.diag (c (i v)) (c (j v)) from eval_coeff _ _ _, flip_sandwich]
  have h := hx.specialize (coeff k A Unit) y f.toRingHom test
  have he : (eval a (fun _ : Unit => X)).comp (coeff k A Unit) = a :=
    AlgHom.ext (eval_coeff _ _)
  have hz : eval a (fun _ : Unit => X) ∘ y = pairLetters (X^2) (X * a v * X) := by
    funext b
    cases b <;> simp [y, l, pairLetters, pow_two]
  rwa [he, hz] at h

end FreeCenter
