module

public import FreeCenter.ReflectionRows

/-! Identification of two even free families in `lem:reflect`, step 3.
The embeddings fix A and identify every specified letter. -/

@[expose] public section

namespace FreeCenter

universe u v

variable {k A ι : Type*} [Field k] [DivisionRing A] [Algebra k A]
  {B : Type u} {C : Type v} [DivisionRing B] [DivisionRing C]
  [Algebra k B] [Algebra k C]

namespace Amalgam

/-- Graded amalgamation as a k-algebra, with the actual factor maps. -/
theorem graded_amalgamate {G : Grading B} {H : Grading C} {P : Grading A}
    (a : A →ₐ[k] B) (b : A →ₐ[k] C)
    (ha : P.Preserves G a.toRingHom) (hb : P.Preserves H b.toRingHom) :
    ∃ (W : Type (max u v)) (_ : DivisionRing W) (_ : Algebra k W)
      (L : Grading W) (i : B →ₐ[k] W) (j : C →ₐ[k] W),
      G.Preserves L i.toRingHom ∧ H.Preserves L j.toRingHom ∧ i.comp a = j.comp b ∧
        Subfield.closure (Set.range i ∪ Set.range j) = ⊤ := by
  let f := a.toRingHom
  let g := b.toRingHom
  let _ := algebra f g k (fun x => ⟨algebraMap k A x, a.commutes x, b.commutes x⟩)
  let i : B →ₐ[k] (model f g).D := { toRingHom := inLeft f g, commutes' _ := rfl }
  let j : C →ₐ[k] (model f g).D :=
    { toRingHom := inRight f g
      commutes' := fun x => by
        change inRight f g (algebraMap k C x) = inLeft f g (algebraMap k B x)
        rw [← b.commutes, ← a.commutes]
        exact (agree f g _).symm }
  obtain ⟨L, hl, hr⟩ := graded_fractions ha hb
  exact ⟨_, inferInstance, inferInstance, L, i, j, hl, hr, AlgHom.ext (agree f g),
    generate_fractions f g⟩

/-- If the left family is even and the right ring is regarded as even,
then both can be embedded with the free entries identified. -/
theorem glue_free {G : Grading B} {a : A →ₐ[k] B} {b : A →ₐ[k] C}
    {x : ι → B} {y : ι → C}
    (hx : FreeLetters a x) (hy : FreeLetters b y)
    (ha : ∀ t, G.Even (a t)) (he : ∀ j, G.Even (x j)) :
    ∃ (W : Type (max u v)) (_ : DivisionRing W) (_ : Algebra k W)
      (L : Grading W) (i : B →ₐ[k] W) (j : C →ₐ[k] W),
      G.Preserves L i.toRingHom ∧ (∀ t, L.Even (j t)) ∧ i.comp a = j.comp b ∧
        (∀ l, i (x l) = j (y l)) ∧ Subfield.closure (Set.range i ∪ Set.range j) = ⊤ := by
  obtain ⟨f, hf, hfx, _⟩ := hx.embedding
  obtain ⟨g, hg, hgy, _⟩ := hy.embedding
  have h₁ : (Grading.trivial _).Preserves G f.toRingHom := by
    intro z
    have hz := Grading.even_image (f := f) (G := G)
      (fun t => by rw [hf]; exact ha t) (fun l => by rw [hfx]; exact he l) z
    exact (show G.proj (f z) = 0 from hz).trans (map_zero f).symm
  have h₂ : (Grading.trivial _).Preserves (Grading.trivial _) g.toRingHom :=
    fun _ => (map_zero g).symm
  obtain ⟨W, _, _, L, i, j, hi, hj, hij, hgen⟩ := graded_amalgamate f g h₁ h₂
  have H (z) : i (f z) = j (g z) := DFunLike.congr_fun hij z
  refine ⟨_, inferInstance, inferInstance, L, i, j, hi,
    fun t => hj.even (show (Grading.trivial C).Even t from rfl), ?_, ?_, hgen⟩
  · apply AlgHom.ext
    intro t
    change i (a t) = j (b t)
    rw [← hf, ← hg, H]
  · intro l
    rw [← hfx, ← hgy, H]

end Amalgam
end FreeCenter
