module

public import FreeCenter.Split

/-! Free extension by letters of prescribed parities in `lem:reflect`
and `con:initial`. -/

@[expose] public section

namespace FreeCenter

open LetterRing

variable {k A D ι : Type*} [Field k] [DivisionRing A] [DivisionRing D]
  [Algebra k A] [Algebra k D]

namespace Grading

theorem scalar_tri {R : Type*} [Ring R] [Algebra k R] (x : k) :
    tri (algebraMap k R x) 0 (algebraMap k R x) = algebraMap k (Block R) x := by
  ext (i | i) (j | j) <;> simp [Matrix.algebraMap_matrix_apply, tri, cell]

/-- Adjoin a free family with individually specified parities, retaining
the original grading on the coefficient division ring. -/
theorem free_extension (G : Grading A) (hk : ∀ a : k, G.Even (algebraMap k A a)) (p : ι → Bool) :
    ∃ H : Grading (FreeField k A ι), G.Preserves H (freeCoeff k A ι).toRingHom ∧
      ∀ l, H.HasParity (p l) (freeVar k A ι l) := by
  let c := coeff k A ι
  let b := letter k A ι
  let a : A →ₐ[k] Block (LetterRing k A ι) :=
    { toRingHom := G.encode c.toRingHom
      commutes' := fun r => by
        change G.encode c.toRingHom (algebraMap k A r) = _
        rw [encode_apply, G.sign_apply, show G.proj (algebraMap k A r) = 0 from hk r,
          sub_zero, sub_zero, map_zero]
        change tri (c _) _ (c _) = _
        rw [c.commutes, scalar_tri] }
  let y (l) := if p l then tri (-(b l)) (b l) (b l) else tri (b l) 0 (b l)
  let F := (eval a y).toRingHom
  have he (t : A) : F (c t) = G.encode c.toRingHom t := eval_coeff a y t
  have hl (l) : F (b l) = y l := eval_letter a y l
  have hs (x) : Splits F x := by
    induction x using LetterRing.induction with
    | const t => exact splits_of_encode _ _ he t
    | var l =>
      by_cases hp : p l = true
      · exact IsOdd.splits ((hl l).trans (ite_eq_left hp))
      · exact IsEven.splits ((hl l).trans (ite_eq_right hp))
    | add x z hx hz => exact hx.add hz
    | mul x z hx hz => exact hx.mul hz
  let J := ofSplits F hs
  have hc : G.Preserves J c.toRingHom := preserves_of_encode F hs G _ he
  obtain ⟨H, hH⟩ := (freeInclusion_full k A ι).extend_grading J
  refine ⟨H, hc.comp hH, fun l => ?_⟩
  unfold HasParity
  split
  · apply hH.odd
    exact read_tri F ((hl l).trans (ite_eq_left ‹p l = true›))
  · apply hH.even
    exact read_tri F ((hl l).trans (ite_eq_right ‹¬ p l = true›))

/-- The extension by even letters used in step 2 of `lem:reflect`. -/
theorem free_even (G : Grading A) (hk : ∀ a : k, G.Even (algebraMap k A a)) (ι : Type*) :
    ∃ H : Grading (FreeField k A ι), G.Preserves H (freeCoeff k A ι).toRingHom ∧
      ∀ l, H.Even (freeVar k A ι l) := by
  obtain ⟨H, he, hl⟩ := G.free_extension hk (fun _ : ι => false)
  exact ⟨H, he, hl⟩

theorem Even.add {G : Grading D} {x y : D} (hx : G.Even x) (hy : G.Even y) :
    G.Even (x+y) := G.even.add_mem hx hy

theorem Even.neg {G : Grading D} {x : D} (hx : G.Even x) : G.Even (-x) := G.even.neg_mem hx

theorem even_image {G : Grading D} {f : FreeField k A ι →ₐ[k] D}
    (hc : ∀ t, G.Even (f (freeCoeff k A ι t)))
    (hx : ∀ j, G.Even (f (freeVar k A ι j))) :
    ∀ x, G.Even (f x) := by
  have h : letterField (freeCoeff k A ι) (freeVar k A ι) ≤ G.even.comap f.toRingHom := by
    apply Subfield.closure_le.mpr
    rintro _ (⟨t, rfl⟩ | ⟨j, rfl⟩)
    · exact hc t
    · exact hx j
  rw [freeVar_generates] at h
  exact fun _ => h (Subfield.mem_top _)

end Grading
end FreeCenter
