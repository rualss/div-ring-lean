module

public import FreeCenter.Monotonicity
public import FreeCenter.Specialization

/-! Rational substitutions preserving freeness in `rem:full`.
A valid test may recover free letters in a different division ring. -/

@[expose] public section

namespace FreeCenter

open LetterRing

variable {k A B D W R ι κ : Type*} [Field k] [DivisionRing A] [DivisionRing B]
  [DivisionRing D] [Ring W] [Ring R]
  [Algebra k A] [Algebra k B] [Algebra k D] [Algebra k W]

/-- Freeness by specialization of rational coefficients and letters.
Each coefficient and each letter has its own common linear representation.
The test may take values in matrices of any positive finite size. -/
theorem FreeLetters.of_linked [RankCondition W] {i : R →+* D} {j : R →+* W}
    (hi : InvertsFull i) {a : A →ₐ[k] D} {b : A →ₐ[k] W}
    {x : ι → D} {y : ι → W} (ha : ∀ t, Linked i j (a t) (b t))
    (hx : ∀ l, Linked i j (x l) (y l)) (hy : InvertsFull (eval b y).toRingHom) :
    FreeLetters a x := by
  have he (z : LetterRing k A ι) : Linked i j (eval a x z) (eval b y z) := by
    induction z using LetterRing.induction with
    | const t => rw [eval_coeff, eval_coeff]; exact ha _
    | var l => rw [eval_letter, eval_letter]; exact hx _
    | add z t hz ht => rw [map_add, map_add]; exact hz.add ht
    | mul z t hz ht => rw [map_mul, map_mul]; exact hz.mul ht
  rw [freeLetters_iff_inverts]
  intro n _ _ M hM
  exact (MatrixLinked.of_entries (i := i) (j := j) (fun u v => he (M u v))).unit hi (hy n M hM)

theorem linked_coeff (a : A →ₐ[k] D) (b : A →ₐ[k] W) (x : ι → D) (y : ι → W) (t : A) :
    Linked (eval a x).toRingHom (eval b y).toRingHom (a t) (b t) := by
  have he := Linked.scalar (eval a x).toRingHom (eval b y).toRingHom (coeff k A ι t)
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, eval_coeff] using he

theorem linked_letter (a : A →ₐ[k] D) (b : A →ₐ[k] W) (x : ι → D) (y : ι → W) (l : ι) :
    Linked (eval a x).toRingHom (eval b y).toRingHom (x l) (y l) := by
  have he := Linked.scalar (eval a x).toRingHom (eval b y).toRingHom (letter k A ι l)
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, eval_letter] using he

theorem FreeLetters.inverts {i : A →ₐ[k] D} {x : ι → D} (h : FreeLetters i x) :
    InvertsFull (eval i x).toRingHom := (freeLetters_iff_inverts _ _).mp h

/-- Subfamilies remain free, including permutations of the index set. -/
theorem FreeLetters.reindex {i : A →ₐ[k] D} {x : ι → D} (h : FreeLetters i x)
    (e : κ → ι) (he : Function.Injective e) : FreeLetters i (x ∘ e) := by
  let a := freeCoeff k A κ
  let z := freeVar k A κ
  let y := Function.extend e z (fun _ => 0)
  apply FreeLetters.of_linked h.inverts (linked_coeff i a x y) _ (freeVar_free k A κ).inverts
  intro l
  have ht := linked_letter i a x y (e l)
  rwa [show y (e l) = z l from he.extend_apply ..] at ht

-- No executable constructor tags are needed for this syntax.
set_option genCtorIdx false in
/-- A noncommutative rational expression. Its evaluation is partial:
an inverse node is legitimate only at a nonzero argument. -/
inductive RationalExpr (A ι : Type*) where
  | coeff : A → RationalExpr A ι
  | var : ι → RationalExpr A ι
  | add : RationalExpr A ι → RationalExpr A ι → RationalExpr A ι
  | mul : RationalExpr A ι → RationalExpr A ι → RationalExpr A ι
  | neg : RationalExpr A ι → RationalExpr A ι
  | inv : RationalExpr A ι → RationalExpr A ι

namespace RationalExpr

def eval (i : A →ₐ[k] D) (x : ι → D) : RationalExpr A ι → D
  | .coeff a => i a
  | .var l => x l
  | .add s t => eval i x s + eval i x t
  | .mul s t => eval i x s * eval i x t
  | .neg s => -eval i x s
  | .inv s => (eval i x s)⁻¹

def Defined (i : A →ₐ[k] D) (x : ι → D) : RationalExpr A ι → Prop
  | .coeff _ | .var _ => True
  | .add s t | .mul s t => Defined i x s ∧ Defined i x t
  | .neg s => Defined i x s
  | .inv s => Defined i x s ∧ eval i x s ≠ 0

/-- Every denominator valid at a test point is valid at free letters.
The outputs stay linked, including through nested inverses. -/
theorem linked {L : Type*} [DivisionRing L] [Algebra k L] (a : A →ₐ[k] D)
    (x : ι → D) (hx : FreeLetters a x) (b : A →ₐ[k] L) (y : ι → L)
    (t : RationalExpr A ι) (ht : Defined b y t) :
    Defined a x t ∧ Linked (LetterRing.eval a x).toRingHom (LetterRing.eval b y).toRingHom
      (eval a x t) (eval b y t) := by
  induction t with
  | coeff r => exact ⟨trivial, linked_coeff a b x y r⟩
  | var l => exact ⟨trivial, linked_letter a b x y l⟩
  | add s t hs ht' =>
    obtain ⟨ds, ls⟩ := hs ht.1
    obtain ⟨dt, lt⟩ := ht' ht.2
    exact ⟨⟨ds, dt⟩, ls.add lt⟩
  | mul s t hs ht' =>
    obtain ⟨ds, ls⟩ := hs ht.1
    obtain ⟨dt, lt⟩ := ht' ht.2
    exact ⟨⟨ds, dt⟩, ls.mul lt⟩
  | neg s hs =>
    obtain ⟨ds, ls⟩ := hs ht
    exact ⟨ds, ls.neg⟩
  | inv s hs =>
    obtain ⟨ds, ls⟩ := hs ht.1
    exact ⟨⟨ds, (ls.unit_of_specialization hx.inverts (isUnit_iff_ne_zero.mpr ht.2)).ne_zero⟩,
      ls.inv_of_specialization hx.inverts ht.2⟩

end RationalExpr

/-- Reversible rational substitutions in `rem:full`. A right inverse at
the canonical free letters is enough. Thus every two-sided reversible
substitution is covered. -/
theorem FreeLetters.rational {i : A →ₐ[k] D} {x : ι → D} (hx : FreeLetters i x)
    (t : κ → RationalExpr A ι) (y : ι → FreeField k A κ)
    (hd : ∀ a, (t a).Defined (freeCoeff k A κ) y)
    (he : ∀ a, (t a).eval (freeCoeff k A κ) y = freeVar k A κ a) :
    (∀ a, (t a).Defined i x) ∧ FreeLetters i (fun a => (t a).eval i x) := by
  have h a := (t a).linked i x hx _ y (hd a)
  refine ⟨fun a => (h a).1, ?_⟩
  apply FreeLetters.of_linked hx.inverts (linked_coeff i (freeCoeff k A κ) x y) _
    (freeVar_free k A κ).inverts
  intro a
  rw [← he]
  exact (h a).2

end FreeCenter
