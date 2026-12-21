module

public import FreeCenter.Derivation
public import FreeCenter.Grading
import Mathlib.Tactic.Abel

/-! Continuation of ℤ/2-gradings to full-matrix fraction division rings
(`lem:grading`, §3). -/

@[expose] public section

namespace FreeCenter

variable {R D : Type*} [Ring R] [DivisionRing D] {i : R →+* D}

/-- The sign identity, expressed without division by two. -/
private theorem sign_extension (h : FullFraction i) (G : Grading R)
    (τ : D →+* D) (δ : D →+ D)
    (hτ : ∀ a, τ (i a) = i (G.sign a)) (hd : ∀ a, δ (i a) = i (G.proj a))
    (hm : ∀ x y, δ (x * y) = τ x * δ y + δ x * y) :
    ∀ x, τ x = x - δ x - δ x := by
  let d : D →+ D := τ.toAddMonoidHom - (AddMonoidHom.id D - δ - δ)
  have he (x) : d x = τ x - (x - δ x - δ x) := rfl
  have hi (a) : d (i a) = 0 := by
    rw [he, hτ, hd, G.sign_apply, map_sub, map_sub, sub_self]
  have hmul (x y) (hx : d x = 0) : d (x * y) = τ x * d y := by
    rw [he, sub_eq_zero] at hx
    rw [he, he, map_mul, hm, hx]
    simp only [sub_mul, mul_sub]
    abel
  exact fun x => sub_eq_zero.mp (h.vanish d τ hi hmul x)

/-- In particular, the odd projection is idempotent on *all* fractions.
This is the step that cannot be deduced from the sign alone in
characteristic two. -/
private theorem projection_extension (h : FullFraction i) (G : Grading R)
    (τ : D →+* D) (δ : D →+ D)
    (hτ : ∀ a, τ (i a) = i (G.sign a)) (hd : ∀ a, δ (i a) = i (G.proj a))
    (hm : ∀ x y, δ (x * y) = τ x * δ y + δ x * y)
    (ht : ∀ x, τ x = x - δ x - δ x) : ∀ x, δ (δ x) = δ x := by
  have hτ₂ : τ.comp τ = RingHom.id D := by
    apply h.hom_ext
    ext a
    change τ (τ (i a)) = i a
    rw [hτ, hτ, show G.sign (G.sign a) = a from G.sign.left_inv a]
  have h₂ (x : D) : τ (τ x) = x := DFunLike.congr_fun hτ₂ x
  let d := δ.comp δ - δ
  have he (x) : d x = δ (δ x) - δ x := rfl
  have hi (a) : d (i a) = 0 := by rw [he, hd, hd, G.idem, sub_self]
  have hmul (x y) (hx : d x = 0) : d (x * y) = RingHom.id D x * d y := by
    rw [he, sub_eq_zero] at hx
    have hg : δ (τ x) = -δ x := by rw [ht, map_sub, map_sub, hx, sub_self, zero_sub]
    have hg' : τ (δ x) = -δ x := by rw [ht, hx, sub_self, zero_sub]
    rw [he, he, hm, map_add, hm, hm, h₂, hg, hg', hx, ht, RingHom.id_apply]
    simp only [neg_mul, sub_mul, mul_sub]
    abel
  exact fun x => sub_eq_zero.mp (h.vanish d (RingHom.id D) hi hmul x)

/-- First assertion of `lem:grading`, lines 311–312, for any ring with a
full-matrix fraction division ring. The continuation preserves the given
projection on the entire original ring, even in characteristic two. -/
theorem FullFraction.extend_grading (h : FullFraction i) (G : Grading R) :
    ∃ H : Grading D, G.Preserves H i := by
  obtain ⟨τ, δ, hτ, hd, h₁, hm⟩ := h.extend_twisted G.sign G.proj G.one G.mul_sign
  have ht := sign_extension h G τ δ hτ hd hm
  have he := projection_extension h G τ δ hτ hd hm ht
  refine ⟨⟨δ, h₁, he, ?_⟩, hd⟩
  intro x y
  rw [hm, ht, sub_mul, mul_sub]
  abel

/-- A grading on a generated division ring is determined by its values
on the generators. -/
theorem Grading.ext_of_generates {G H : Grading D} {X : Set D}
    (hX : Subfield.closure X = ⊤) (he : ∀ x ∈ X, G.proj x = H.proj x) : G = H := by
  have hp (x : D) : G.proj x = H.proj x := by
    have hx : x ∈ Subfield.closure X := by rw [hX]; exact Subfield.mem_top _
    induction hx using Subfield.closure_induction with
    | mem a ha => exact he a ha
    | one => rw [G.one, H.one]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | neg a _ ha => rw [map_neg, map_neg, ha]
    | inv a _ ha => rw [G.proj_inv, H.proj_inv, G.sign_apply, H.sign_apply, ha]
    | mul a b _ _ ha hb => rw [G.mul, H.mul, ha, hb]
  have := AddMonoidHom.ext hp
  cases G
  cases H
  congr

/-- Both assertions of `lem:grading`, with uniqueness of the extension
and uniqueness of the even coordinates in the odd-unit assertion. -/
theorem grading_fraction_and_coordinates (h : FullFraction i) (G : Grading R) :
    (∃! H : Grading D, G.Preserves H i) ∧
    ∀ (H : Grading D) (s : D), H.Odd s → s ≠ 0 → ∀ x : D,
      ∃! p : H.even × H.even, (p.1 : D) + (p.2 : D) * s = x := by
  obtain ⟨H, hH⟩ := h.extend_grading G
  refine ⟨⟨H, hH, fun J hJ => ?_⟩, fun J _ hs hn x => J.odd_decomposition hs hn x⟩
  apply Grading.ext_of_generates h.generates
  rintro _ ⟨x, rfl⟩
  rw [hJ, hH]

end FreeCenter
