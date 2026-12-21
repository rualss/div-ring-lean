module

public import FreeCenter.Conjugator
public import FreeCenter.Amalgam.Intersection
public import FreeCenter.Projective

/-! The double centralizer and exact center of an existentially closed
division ring (`lem:ec`(d), §3). -/

@[expose] public section

namespace FreeCenter

universe u

variable {k : Type*} [Field k] {V : Type u} [DivisionRing V] [Algebra k V]

/-- Separate a single element outside a division subring by conjugating
one copy of V onto another over the subring. -/
theorem separates_in_extension (E : Subfield V) (hk : ∀ a : k, algebraMap k V a ∈ E)
    {z : V} (hz : z ∉ E) :
    ∃ (W : Type u) (_ : DivisionRing W) (_ : Algebra k W)
      (i : V →ₐ[k] W) (w : W), (∀ x ∈ E, i x * w = w * i x) ∧ i z * w ≠ w * i z := by
  obtain ⟨B, _, _, f, g, he⟩ := Amalgam.two_copies k E hk
  obtain ⟨W, _, _, j, v, hv⟩ := conj_extension f g
  refine ⟨W, inferInstance, inferInstance, j.comp f, v, ?_, ?_⟩
  · intro x hx
    exact ((ad_eq_iff _ _ _).mp ((hv x).trans (congrArg j ((he x).mpr hx).symm))).symm
  · intro h
    have hc : ad v (j (f z)) = j (f z) := (ad_eq_iff _ _ _).mpr h.symm
    exact hz ((he z).mp (j.toRingHom.injective (hc.symm.trans (hv z))))

open Term

/-- The noncommutation requirement is an inequation. -/
theorem EC.separator (h : EC k V) (X : Set V) (hX : X.Finite)
    {z : V} (hz : z ∉ generated k X) :
    ∃ w ∈ centralizer X, z * w ≠ w * z := by
  obtain ⟨W, _, _, i, v, hv, hn⟩ :=
    separates_in_extension _ (scalar_mem_generated k X) hz
  let pair (x : V) : Term V Unit × Term V Unit := (param x * var (), var () * param x)
  let S : System V Unit := ⟨pair '' X, {pair z}, hX.image _, Set.finite_singleton _⟩
  have he : S.Solved i.toRingHom (fun _ => v) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hv _ (subset_generated k _ hx)
    · rintro _ rfl; exact hn
  obtain ⟨x, hx, hx'⟩ := h.transfer _ (centralOver_algHom i) S _ he
  exact ⟨x (), mem_centralizer.mpr fun y hy => hx _ ⟨y, hy, rfl⟩, hx' _ rfl⟩

/-- `lem:ec`(d). The second centralizer is taken in V, over the same base k. -/
theorem EC.double_centralizer (h : EC k V) (X : Set V) (hX : X.Finite) :
    centralizer (centralizer X : Set V) = generated k X := by
  apply le_antisymm
  · intro z hz
    by_contra hn
    obtain ⟨w, hw, hne⟩ := h.separator X hX hn
    exact hne (mem_centralizer.mp hz w hw).symm
  · have he := generated_le_double k (⊤ : Subfield V) X
    simpa only [centralizerIn, top_inf_eq] using he

@[simp] theorem centralizer_empty (V : Type*) [DivisionRing V] :
    centralizer (∅ : Set V) = ⊤ := by
  apply top_unique
  intro x _
  rw [mem_centralizer]
  simp

/-- The exact center, including when k is finite. -/
theorem EC.center (h : EC k V) : ringCenter V = (algebraMap k V).fieldRange := by
  have he := h.double_centralizer ∅ Set.finite_empty
  rw [centralizer_empty, generated_empty] at he
  exact he

theorem EC.unit_center (h : EC k V) :
    Subgroup.center Vˣ = unitsOf (algebraMap k V).fieldRange := by
  rw [← h.center, unitsOf_ringCenter]

/-- A free letter is never a scalar, by specializing to zero and one. -/
theorem FreeLetters.not_coeff {A ι : Type*} [DivisionRing A] [Algebra k A]
    {i : A →ₐ[k] V} {x : ι → V} (h : FreeLetters i x) (j : ι) (a : A) : x j ≠ i a := by
  intro he
  have hi := ((freeLetters_iff_inverts _ _).mp h).injective
  have hx : LetterRing.letter k A ι j = LetterRing.coeff k A ι a :=
    hi ((LetterRing.eval_letter i x j).trans (he.trans (LetterRing.eval_coeff i x a).symm))
  have hz := congrArg (LetterRing.eval i (fun _ : ι => 0)) hx
  have hu := congrArg (LetterRing.eval i (fun _ : ι => 1)) hx
  simp only [LetterRing.eval_letter, LetterRing.eval_coeff] at hz hu
  exact zero_ne_one (hz.trans hu.symm)

/-- EC forces noncommutativity. This supplies the nonidentity
projective conjugacy class in `cor:ec-simple`. -/
theorem EC.noncommuting (h : EC k V) : ∃ x y : V, x * y ≠ y * x := by
  let A := FreeField k V Unit
  let j := freeCoeff k V Unit
  let x := freeVar k V Unit ()
  have hx : x ∉ (algebraMap k A).fieldRange := by
    rintro ⟨c, hc⟩
    exact (freeVar_free k V Unit).not_coeff () (algebraMap k V c)
      (hc.symm.trans (j.commutes c).symm)
  obtain ⟨_, _, _, i, y, _, hn⟩ :=
    separates_in_extension _ (algebraMap k A).mem_fieldRange_self hx
  let S : System V Bool :=
    ⟨∅, {(var false * var true, var true * var false)}, Set.finite_empty, Set.finite_singleton _⟩
  have he : S.Solved (i.comp j).toRingHom (fun b => if b then y else i x) :=
    ⟨by simp [S], by rintro _ rfl; exact hn⟩
  obtain ⟨v, _, hv⟩ := h.transfer _ (centralOver_algHom (i.comp j)) _ _ he
  exact ⟨v false, v true, hv _ rfl⟩

end FreeCenter
