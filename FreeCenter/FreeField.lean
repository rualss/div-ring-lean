module

public import FreeCenter.LetterLength
public import FreeCenter.FractionExistence
public import FreeCenter.FreeLetters

/-! The free division ring of `def:free`, and the existence and
continuation assertions of `lem:grading`. -/

@[expose] public section

namespace FreeCenter

universe u

variable {R : Type u} [Ring R] {D : Type*} [DivisionRing D]

/-- A chosen model of the full-matrix fraction ring. -/
structure Fraction (R : Type u) [Ring R] where
  D : Type u
  [ring : DivisionRing D]
  of : R →+* D
  full : FullFraction of

attribute [instance] Fraction.ring

noncomputable def RankSplit.fraction [Nontrivial R] (h : RankSplit R) : Fraction R :=
  Classical.choice (show Nonempty (Fraction R) from by
    obtain ⟨_, _, i, hi⟩ := h.exists_fraction
    exact ⟨⟨_, i, hi⟩⟩)

/-- Central elements of the original ring remain central in the
generated fraction division ring. -/
theorem FullFraction.central {i : R →+* D} (h : FullFraction i)
    {a : R} (ha : ∀ b, a * b = b * a) (x : D) : i a * x = x * i a := by
  have he : Subfield.closure (Set.range i) ≤ centralizer {i a} := by
    rw [Subfield.closure_le]
    rintro _ ⟨b, rfl⟩
    apply mem_centralizer.mpr
    rintro _ rfl
    rw [← map_mul, ha, map_mul]
  rw [h.generates] at he
  exact mem_centralizer.mp (he (Subfield.mem_top x)) (i a) rfl

variable (k : Type*) [Field k]

/-- The canonical k-algebra on a model, using the specified embedding. -/
@[instance_reducible] noncomputable def Fraction.algebra [Algebra k R] (F : Fraction R) : Algebra k F.D :=
  (F.of.comp (algebraMap k R)).toAlgebra' fun a => F.full.central (Algebra.commutes a)

open LetterRing

variable (A ι : Type*) [DivisionRing A] [Algebra k A]

instance LetterRing.nontrivial : Nontrivial (LetterRing k A ι) :=
  (coeff_injective (k := k) (A := A) (ι := ι)).nontrivial

/-- The existence part of the free-letter construction, obtained from
the weak algorithm and the solution module. -/
noncomputable def letterModel : Fraction (LetterRing k A ι) :=
  (LetterRing.rankSplit k A ι).fraction

/-- The division ring F_A(X) from lines 273–277. -/
def FreeField := (letterModel k A ι).D

noncomputable instance : DivisionRing (FreeField k A ι) := (letterModel k A ι).ring

noncomputable instance : Algebra k (FreeField k A ι) := (letterModel k A ι).algebra k

/-- The free product embeds in the chosen full-matrix fraction ring. -/
noncomputable def freeInclusion : LetterRing k A ι →ₐ[k] FreeField k A ι where
  toRingHom := (letterModel k A ι).of
  commutes' _ := rfl

theorem freeInclusion_full : FullFraction (freeInclusion k A ι).toRingHom :=
  (letterModel k A ι).full

noncomputable def freeCoeff : A →ₐ[k] FreeField k A ι :=
  (freeInclusion k A ι).comp (coeff k A ι)

noncomputable def freeVar (l : ι) : FreeField k A ι :=
  freeInclusion k A ι (letter k A ι l)

theorem free_eval : eval (freeCoeff k A ι) (freeVar k A ι) = freeInclusion k A ι := by
  have he : (eval (freeCoeff k A ι) (freeVar k A ι)).toRingHom =
      (freeInclusion k A ι).toRingHom :=
    LetterRing.hom_ext (fun _ => eval_coeff _ _ _) (fun _ => eval_letter _ _ _)
  apply AlgHom.ext
  intro x
  exact DFunLike.congr_fun he x

theorem freeVar_free : FreeLetters (freeCoeff k A ι) (freeVar k A ι) := by
  rw [freeLetters_iff_inverts, free_eval]
  exact (freeInclusion_full k A ι).inverts

theorem freeVar_generates : letterField (freeCoeff k A ι) (freeVar k A ι) = ⊤ := by
  rw [← closure_range_eval, free_eval]
  exact (freeInclusion_full k A ι).generates

/-- Exact isomorphism test of `def:free`, now using the constructed F_A(X). -/
theorem freeLetters_iff [Algebra k D] (i : A →ₐ[k] D) (x : ι → D) :
    FreeLetters i x ↔ ∃ e : FreeField k A ι ≃+* letterField i x,
      (∀ a, (e (freeCoeff k A ι a) : D) = i a) ∧
      (∀ l, (e (freeVar k A ι l) : D) = x l) :=
  freeLetters_iff_equiv i x (freeInclusion_full k A ι)

/-- `lem:grading`, lines 310–314. The given k-even grading extends to
the constructed free division ring, uniquely. For the second assertion in
an arbitrary graded division ring see `Grading.odd_decomposition`. -/
theorem freeField_grading (G : Grading (LetterRing k A ι))
    (hk : ∀ a : k, G.Even (algebraMap k (LetterRing k A ι) a)) :
    ∃! H : Grading (FreeField k A ι), G.Preserves H (freeInclusion k A ι).toRingHom ∧
      ∀ a : k, H.Even (algebraMap k (FreeField k A ι) a) :=
  (letter_grading (freeInclusion_full k A ι) G hk).1

end FreeCenter
