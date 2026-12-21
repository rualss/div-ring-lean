module

public import FreeCenter.GlueFree

/-! Simultaneous graded reflection (`lem:reflect`, lines 434–445).
The two rows of data are indexed independently of the reserve. -/

@[expose] public section

namespace FreeCenter

universe u v w z r

variable {k : Type u} {A : Type*} {B : Type v} {T : Type w} {ι : Type z} {κ : Type r}
  [Field k] [DivisionRing A] [DivisionRing B] [DivisionRing T]
  [Algebra k A] [Algebra k B] [Algebra k T]

/-- Joint freeness of the two inputs per row and the reserve, as required
on the even side of `lem:reflect`. -/
def RowFree (q : A →ₐ[k] T) (l h : ι → T) (w : κ → T) : Prop :=
  FreeLetters q (Sum.elim (Sum.elim l h) w)

/-- `lem:reflect`. B is the larger graded ring, T the entirely even one,
and A is their common even base. Only the equality s² = c ∈ A is needed
from the smaller graded extension. Both freeness statements refer to
the *entire* indicated images, including all of T. -/
theorem reflect_rows {G : Grading B} (hk : ∀ t : k, G.Even (algebraMap k B t))
    (f : A →ₐ[k] B) (hf : ∀ t, G.Even (f t)) (q : A →ₐ[k] T)
    (s : Bˣ) (hs : G.Odd s) {c : A} (hc : f c = (s : B) * s)
    {l h : ι → T} {w : κ → T} (hw : RowFree q l h w)
    (a b : ι → Bˣ) (d : ι → B) (ha : ∀ j, G.Even (a j)) (hb : ∀ j, G.Even (b j))
    (hd : ∀ j, G.Even (d j)) :
    ∃ (D : Type (max u v w z r)) (_ : DivisionRing D) (_ : Algebra k D)
      (H : Grading D) (i : B →ₐ[k] D) (j : T →ₐ[k] D),
      let t := Units.map i.toRingHom.toMonoidHom s
      G.Preserves H i.toRingHom ∧ (∀ x, H.Even (j x)) ∧ i.comp f = j.comp q ∧
        (∀ m, ad t (j (h m)) = i (a m) * j (l m) * i (b m) + i (d m)) ∧
        FreeLetters j (ad t ∘ (j ∘ w)) ∧ FreeLetters ((adAlg k t).comp j) (j ∘ w) := by
  let i₀ := freeCoeff k B (ι ⊕ κ)
  let x := freeVar k B (ι ⊕ κ) ∘ Sum.inl
  let z := freeVar k B (ι ⊕ κ) ∘ Sum.inr
  let u := Units.map i₀.toRingHom.toMonoidHom s
  let y (m) := ad u⁻¹ (i₀ (a m) * x m * i₀ (b m) + i₀ (d m))
  obtain ⟨L, hi, hx⟩ := Grading.free_even G hk (ι ⊕ κ)
  have he : FreeLetters i₀ (Sum.elim x z) := by
    convert freeVar_free k B (ι ⊕ κ) using 1
    funext j
    cases j <;> rfl
  have H₀ : FreeLetters (i₀.comp f) (rowFamily x y z (ad u ∘ z)) :=
    free_row_family hk f hf hs a b d ha hb hd _ x z he
  have hu : L.Odd u := hi.odd hs
  have hui : L.Odd (↑u⁻¹ : FreeField k B (ι ⊕ κ)) := by
    rw [Units.val_inv_eq_inv_val]; exact hu.inv
  have hy (m) : L.Even (y m) :=
    hui.conj_even ((((hi.even (ha m)).mul (hx _)).mul (hi.even (hb m))).add (hi.even (hd m)))
  have ht (j) : L.Even (rowFamily x y z (ad u ∘ z) j) := by
    rcases j with (((m | m) | m) | m)
    · exact hx _
    · exact hy _
    · exact hx _
    · exact hu.conj_even (hx _)
  let j₀ := freeCoeff k T κ
  let v := freeVar k T κ
  have H₁ : FreeLetters (j₀.comp q) (rowFamily (j₀ ∘ l) (j₀ ∘ h) (j₀ ∘ w) v) := by
    have H := FreeLetters.join hw (freeVar_free k T κ)
    convert H using 1
    funext j
    rcases j with (((m | m) | m) | m) <;> rfl
  obtain ⟨D, _, _, H, I, J, hI, hJ, hIJ, hr, _⟩ :=
    Amalgam.glue_free H₀ H₁ (fun a => hi.even (hf a)) ht
  let i := I.comp i₀
  let j := J.comp j₀
  let t := Units.map i.toRingHom.toMonoidHom s
  have hij : i.comp f = j.comp q := hIJ
  have hm : Units.map I.toRingHom.toMonoidHom u = t := rfl
  have hw' : ad t ∘ (j ∘ w) = J ∘ v := by
    funext m
    have e : I (ad u (z m)) = J (v m) := hr (.inr m)
    have hZ : I (z m) = j (w m) := hr (.inl (.inr m))
    rw [ad_map, hm, hZ] at e
    exact e
  have hw₁ : FreeLetters j (ad t ∘ (j ∘ w)) := by
    rw [hw']
    exact (freeLetters_map_iff J j₀ v).mpr (freeVar_free k T κ)
  have hct : j (q c) = (t : D) * t := by
    have e : i (f c) = j (q c) := DFunLike.congr_fun hij c
    rw [← e, hc, map_mul]
    rfl
  refine ⟨D, inferInstance, inferInstance, H, i, j, hi.comp hI, fun _ => hJ _, hij,
    ?_, hw₁, hw₁.reflect_back hct⟩
  intro m
  have hl : I (x m) = j (l m) := hr (.inl (.inl (.inl m)))
  have hh : I (y m) = j (h m) := hr (.inl (.inl (.inr m)))
  unfold y at hh
  rw [ad_map, map_inv, hm, map_add, map_mul, map_mul, hl] at hh
  change ad t (j (h m)) = _
  rw [← hh, ← ad_mul, mul_inv_cancel, ad_one]
  rfl

end FreeCenter
