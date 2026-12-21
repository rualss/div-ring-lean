module

public import FreeCenter.GradedFraction
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot

/-! The algebra A ∗ₖ k⟨X⟩ in `def:free`. We present the coproduct by
generators and relations and prove its universal property over k. -/

@[expose] public section

namespace FreeCenter

variable (k A ι : Type*) [Field k] [DivisionRing A] [Algebra k A]

/-- Relations only on the coefficient letters. In particular there is no
relation forcing an arbitrary letter to commute with A. -/
inductive LetterRel : FreeAlgebra k (A ⊕ ι) → FreeAlgebra k (A ⊕ ι) → Prop where
  | scalar (c : k) : LetterRel (FreeAlgebra.ι k (.inl (algebraMap k A c))) (algebraMap k _ c)
  | add (a b : A) : LetterRel (FreeAlgebra.ι k (.inl (a + b)))
      (FreeAlgebra.ι k (.inl a) + FreeAlgebra.ι k (.inl b))
  | mul (a b : A) : LetterRel (FreeAlgebra.ι k (.inl (a * b)))
      (FreeAlgebra.ι k (.inl a) * FreeAlgebra.ι k (.inl b))

/-- The free product A ∗ₖ k⟨ι⟩. See `LetterRing.coproduct` for the
characterizing property. -/
abbrev LetterRing := RingQuot (LetterRel k A ι)

namespace LetterRing

abbrev mk := RingQuot.mkAlgHom k (LetterRel k A ι)

/-- Coefficients embed as a k-algebra. -/
def coeff : A →ₐ[k] LetterRing k A ι where
  toFun a := mk k A ι (FreeAlgebra.ι k (.inl a))
  map_zero' := by
    have h := RingQuot.mkAlgHom_rel k (LetterRel.scalar (k := k) (A := A) (ι := ι) 0)
    simpa only [map_zero] using h
  map_one' := by
    have h := RingQuot.mkAlgHom_rel k (LetterRel.scalar (k := k) (A := A) (ι := ι) 1)
    simpa only [map_one] using h
  map_add' a b := by
    simpa only [map_add] using RingQuot.mkAlgHom_rel k (LetterRel.add (k := k) (A := A) (ι := ι) a b)
  map_mul' a b := by
    simpa only [map_mul] using RingQuot.mkAlgHom_rel k (LetterRel.mul (k := k) (A := A) (ι := ι) a b)
  commutes' c := (RingQuot.mkAlgHom_rel k (LetterRel.scalar (k := k) (A := A) (ι := ι) c)).trans ((mk k A ι).commutes c)

/-- The specified indeterminates. -/
def letter (j : ι) : LetterRing k A ι := mk k A ι (FreeAlgebra.ι k (.inr j))

/-- The right coproduct map. -/
def freeMap : FreeAlgebra k ι →ₐ[k] LetterRing k A ι := FreeAlgebra.lift k (letter k A ι)

variable {k A ι} {S : Type*} [Semiring S] [Algebra k S]

/-- Induction on finite ring expressions over A and the letters. -/
@[elab_as_elim]
theorem induction {P : LetterRing k A ι → Prop}
    (const : ∀ a, P (coeff k A ι a)) (var : ∀ j, P (letter k A ι j))
    (mul : ∀ a b, P a → P b → P (a * b)) (add : ∀ a b, P a → P b → P (a + b))
    (x : LetterRing k A ι) : P x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (LetterRel k A ι) x
  induction y using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes, ← (coeff k A ι).commutes]; exact const _
  | grade1 a =>
    cases a with
    | inl a => exact const a
    | inr j => exact var j
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb

omit [Algebra k S] in
theorem hom_ext {f g : LetterRing k A ι →+* S}
    (ha : ∀ a, f (coeff k A ι a) = g (coeff k A ι a))
    (hx : ∀ j, f (letter k A ι j) = g (letter k A ι j)) : f = g := by
  apply RingHom.ext
  intro x
  induction x using induction with
  | const a => exact ha a
  | var j => exact hx j
  | add a b h k => rw [map_add, map_add, h, k]
  | mul a b h k => rw [map_mul, map_mul, h, k]

/-- The freely specified substitution into a k-algebra. -/
def eval (i : A →ₐ[k] S) (x : ι → S) : LetterRing k A ι →ₐ[k] S :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (Sum.elim i x), by
    intro a b h
    cases h <;> simp only [FreeAlgebra.lift_ι_apply, Sum.elim_inl, map_add, map_mul, AlgHom.commutes]⟩

@[simp] theorem eval_coeff (i : A →ₐ[k] S) (x : ι → S) (a : A) :
    eval i x (coeff k A ι a) = i a := by
  change eval i x (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (Sum.inl a))) = _
  rw [eval, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

@[simp] theorem eval_letter (i : A →ₐ[k] S) (x : ι → S) (j : ι) :
    eval i x (letter k A ι j) = x j := by
  rw [letter, mk, eval, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

theorem coeff_injective : Function.Injective (coeff k A ι) := by
  intro a b he
  simpa only [eval_coeff, AlgHom.id_apply] using congrArg (eval (AlgHom.id k A) (fun _ : ι => 0)) he

/-- The coproduct property required by the definition at lines 273–277. -/
theorem coproduct (i : A →ₐ[k] S) (g : FreeAlgebra k ι →ₐ[k] S) :
    ∃! h : LetterRing k A ι →ₐ[k] S,
      h.comp (coeff k A ι) = i ∧ h.comp (freeMap k A ι) = g := by
  let x := fun j => g (FreeAlgebra.ι k j)
  refine ⟨eval i x, ⟨AlgHom.ext (eval_coeff i x), ?_⟩, ?_⟩
  · apply FreeAlgebra.hom_ext
    funext j
    rw [Function.comp_apply, Function.comp_apply, AlgHom.comp_apply, freeMap, FreeAlgebra.lift_ι_apply, eval_letter]
  · rintro f ⟨ha, hx⟩
    have he : f.toRingHom = (eval i x).toRingHom := by
      apply hom_ext
      · intro a
        exact (DFunLike.congr_fun ha a).trans (eval_coeff i x a).symm
      · intro j
        have h := DFunLike.congr_fun hx (FreeAlgebra.ι k j)
        rw [AlgHom.comp_apply, freeMap, FreeAlgebra.lift_ι_apply] at h
        exact h.trans (eval_letter i x j).symm
    apply AlgHom.ext
    intro a
    exact DFunLike.congr_fun he a

end LetterRing

end FreeCenter
