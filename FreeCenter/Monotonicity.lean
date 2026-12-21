module

public import FreeCenter.Amalgam.Algebra

/-! Specializations and monotonicity of free extensions (`lem:mono`). -/

@[expose] public section

namespace FreeCenter

section Matrix

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

theorem InvertsFull.comp (i : R →+* S) (hi : InvertsFull i) (j : S →+* T) :
    InvertsFull (j.comp i) := fun _ _ _ A ha => (hi _ A ha).map j.mapMatrix

/-- A test substitution into any ring satisfying the rank condition
detects fullness before specialization. -/
theorem InvertsFull.specialize [RankCondition T] {U : Type*} [Ring U]
    (i : R →+* S) (j : S →+* T) (h : InvertsFull (j.comp i))
    {f : S →+* U} (hf : InvertsFull f) : InvertsFull (f.comp i) := by
  intro n _ _ A ha
  exact hf _ (A.map i) (Full.of_unit_map j (h _ A ha))

end Matrix

open LetterRing

variable {k A B D ι κ : Type*} [Field k] [DivisionRing A] [DivisionRing B] [DivisionRing D]
  [Algebra k A] [Algebra k B] [Algebra k D]

namespace LetterRing

theorem eval_comp {S T : Type*} [Ring S] [Ring T] [Algebra k S] [Algebra k T]
    (f : A →ₐ[k] S) (x : ι → S) (g : S →ₐ[k] T) :
    g.toRingHom.comp (eval f x).toRingHom = (eval (g.comp f) (g ∘ x)).toRingHom := by
  apply hom_ext
  · intro a
    change g (eval f x _) = eval _ _ _
    rw [eval_coeff, eval_coeff]
    rfl
  · intro j
    change g (eval f x _) = eval _ _ _
    rw [eval_letter, eval_letter]
    rfl

end LetterRing

theorem freeLetters_map_iff {L : Type*} [DivisionRing L] [Algebra k L] (g : D →ₐ[k] L)
    (i : A →ₐ[k] D) (x : ι → D) :
    FreeLetters (g.comp i) (g ∘ x) ↔ FreeLetters i x := by
  rw [freeLetters_iff_inverts, freeLetters_iff_inverts, ← eval_comp, invertsFull_comp_iff]

/-- Specialization principle used with matrix blocks in `lem:split`
and `lem:reflect`, and with division rings in `lem:mono`. -/
theorem FreeLetters.specialize {i : B →ₐ[k] D} {x : ι → D} (hx : FreeLetters i x)
    (a : A →ₐ[k] LetterRing k B ι) (p : κ → LetterRing k B ι)
    {T : Type*} [Ring T] [RankCondition T] (j : LetterRing k B ι →+* T)
    (h : InvertsFull (j.comp (eval a p).toRingHom)) :
    FreeLetters ((eval i x).comp a) (eval i x ∘ p) := by
  rw [freeLetters_iff_inverts, ← eval_comp]
  exact InvertsFull.specialize _ j h ((freeLetters_iff_inverts _ _).mp hx)

/-- `lem:mono`, second form. Free over B implies free over A for
any k-embedding A → B, without restrictions on the size of the family. -/
theorem FreeLetters.mono {i : B →ₐ[k] D} {x : ι → D} (hx : FreeLetters i x)
    (a : A →ₐ[k] B) : FreeLetters (i.comp a) x := by
  obtain ⟨W, _, _, u, v, huv, _⟩ := Amalgam.amalgamate (freeCoeff k A ι) a
  let z := u ∘ freeVar k A ι
  let p := (coeff k B ι).comp a
  let e := eval v z
  have he : e.toRingHom.comp (eval p (letter k B ι)).toRingHom =
      u.toRingHom.comp (freeInclusion k A ι).toRingHom := by
    apply LetterRing.hom_ext
    · intro t
      change e (eval p _ _) = u (freeCoeff k A ι t)
      rw [eval_coeff, show p t = coeff k B ι (a t) from rfl, show e _ = _ from eval_coeff v z (a t)]
      exact (DFunLike.congr_fun huv t).symm
    · intro j
      change e (eval p _ _) = u (freeVar k A ι j)
      rw [eval_letter, show e _ = _ from eval_letter v z j]
      rfl
  have ht := hx.specialize p (letter k B ι) e.toRingHom (by
    rw [he]
    exact InvertsFull.comp _ (freeInclusion_full k A ι).inverts _)
  have hc : (eval i x).comp p = i.comp a :=
    AlgHom.ext fun t => eval_coeff i x (a t)
  have hl : eval i x ∘ letter k B ι = x := funext (eval_letter i x)
  rwa [hc, hl] at ht

/-- `lem:mono`, first form. The resulting unital embedding of the
constructed free division rings sends coefficients by a and fixes every
specified letter. It is the only such embedding. -/
theorem freeField_mono (a : A →ₐ[k] B) (ι : Type*) :
    ∃! F : FreeField k A ι →+* FreeField k B ι,
      (∀ t, F (freeCoeff k A ι t) = freeCoeff k B ι (a t)) ∧
        ∀ j, F (freeVar k A ι j) = freeVar k B ι j := by
  have h := (freeVar_free k B ι).mono a
  let e := eval ((freeCoeff k B ι).comp a) (freeVar k B ι)
  obtain ⟨F, hF⟩ := ((freeInclusion_full k A ι).exists_extension_iff e.toRingHom).mpr
    ((freeLetters_iff_inverts _ _).mp h)
  have he (t) : F (freeInclusion k A ι t) = e t := DFunLike.congr_fun hF t
  have hc (t) : F (freeCoeff k A ι t) = freeCoeff k B ι (a t) :=
    (he (coeff k A ι t)).trans (eval_coeff _ _ _)
  have hl (j) : F (freeVar k A ι j) = freeVar k B ι j :=
    (he (letter k A ι j)).trans (eval_letter _ _ _)
  refine ⟨F, ⟨hc, hl⟩, ?_⟩
  rintro G ⟨hg, hg'⟩
  exact (freeInclusion_full k A ι).hom_ext (LetterRing.hom_ext
    (fun t => (hg t).trans (hc t).symm) (fun j => (hg' j).trans (hl j).symm))

end FreeCenter
