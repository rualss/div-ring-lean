module

public import FreeCenter.FreeAction
public import FreeCenter.ECFour

/-! The two substitutions of `lem:coeff`. Work with the actual maps of
A, its free extension B and the skew coefficient division ring K. -/

@[expose] public section

namespace FreeCenter

open LetterRing

variable {k G A K B D ι : Type*} [Field k] [Group G]
  [DivisionRing A] [DivisionRing K] [DivisionRing B] [DivisionRing D]
  [Algebra k A] [Algebra k K] [Algebra k B] [Algebra k D]

/-- Map a generated free extension to a different realization. -/
theorem FreeLetters.transfer {a : A →ₐ[k] B} {x : ι → B} {i : A →ₐ[k] D} {y : ι → D}
    (hx : FreeLetters a x) (hb : letterField a x = ⊤) (hy : FreeLetters i y) :
    ∃ f : B →ₐ[k] D, (∀ t, f (a t) = i t) ∧ ∀ l, f (x l) = y l := by
  obtain ⟨e, he, hl, hr⟩ := hx.embedding
  let g := AlgEquiv.ofBijective e ⟨e.toRingHom.injective,
    RingHom.fieldRange_eq_top_iff.mp (hr.trans hb)⟩
  have hge (z) : g.symm (e z) = z := g.symm_apply_apply z
  refine ⟨hy.lift.comp g.symm.toAlgHom, ?_, ?_⟩
  · intro t
    change hy.lift (g.symm (a t)) = _
    rw [← he, hge, hy.lift_coeff]
  · intro l
    change hy.lift (g.symm (x l)) = _
    rw [← hl, hge, hy.lift_letter]

/-- Linked values extend to a generated division ring by closure induction.
An inverse of zero is treated separately. -/
theorem linked_generated {R : Type*} [Ring R] {i : R →+* D} {j : R →+* K}
    (hi : InvertsFull i) (f : B →+* D) (g : B →+* K) {X : Set B}
    (hx : Subfield.closure X = ⊤) (h : ∀ a ∈ X, Linked i j (f a) (g a)) :
    ∀ a, Linked i j (f a) (g a) := by
  intro a
  have ha : a ∈ Subfield.closure X := by rw [hx]; exact Subfield.mem_top _
  induction ha using Subfield.closure_induction with
  | mem t ht => exact h t ht
  | one => rw [map_one, map_one]; exact Linked.one _ _
  | add s t _ _ hs ht => rw [map_add, map_add]; exact hs.add ht
  | neg s _ hs => rw [map_neg, map_neg]; exact hs.neg
  | mul s t _ _ hs ht => rw [map_mul, map_mul]; exact hs.mul ht
  | inv s _ hs =>
    by_cases hz : s = 0
    · rw [hz, inv_zero, map_zero, map_zero]; exact Linked.zero _ _
    rw [map_inv₀, map_inv₀]
    exact hs.inv_of_specialization hi ((map_ne_zero_iff g g.injective).mpr hz)

/-- Transport a group action by units across a ring embedding. -/
def mapUnits (i : K →ₐ[k] D) (u : G →* Kˣ) : G →* Dˣ :=
  (Units.map i.toRingHom.toMonoidHom).comp u

theorem mapUnits_apply (i : K →ₐ[k] D) (u : G →* Kˣ) (g : G) : (mapUnits i u g : D) = i (u g) :=
  rfl

/-- Extending an ordinary conjugation to linked entries. -/
theorem linked_conjugates (i : K →ₐ[k] B) (j : K →ₐ[k] D) (x : ι → B) (y : ι → D)
    (u : Kˣ) (l : ι) :
    Linked (eval i x).toRingHom (eval j y).toRingHom
      (ad (Units.map i.toRingHom.toMonoidHom u) (x l))
      (ad (Units.map j.toRingHom.toMonoidHom u) (y l)) :=
  ((linked_coeff i j x y (u : K)).mul (linked_letter i j x y l)).mul
    (linked_coeff i j x y (↑u⁻¹ : K))

/-- The orbit gZᵢg⁻¹ in F_K(Z) is free over A as soon as there is a
substitution over K giving a family free over A. -/
theorem free_orbit (i : A →ₐ[k] K) (j : K →ₐ[k] D) (u : G →* Kˣ)
    (y : ι → D)
    (h : FreeLetters (j.comp i) (fun p : G × ι => ad (mapUnits j u p.1) (y p.2))) :
    FreeLetters ((freeCoeff k K ι).comp i)
      (fun p : G × ι => ad (mapUnits (freeCoeff k K ι) u p.1) (freeVar k K ι p.2)) := by
  apply FreeLetters.of_linked (freeVar_free k K ι).inverts
    (fun t => linked_coeff _ j _ y (i t)) _ h.inverts
  exact fun p => linked_conjugates _ _ _ _ (u p.1) p.2

end FreeCenter
