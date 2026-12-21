module

public import FreeCenter.FreeStages
public import FreeCenter.RationalFunction

/-! Free pairs and the elementary substitutions used in `lem:split`
and `lem:reflect`. -/

@[expose] public section

namespace FreeCenter

open LetterRing

variable {k A D ι : Type*} [Field k] [DivisionRing A] [DivisionRing D]
  [Algebra k A] [Algebra k D]

/-- Every individual free letter is transcendental over the central
field, by specializing that letter to the rational indeterminate. -/
theorem FreeLetters.transcendental {i : A →ₐ[k] D} {x : ι → D} (h : FreeLetters i x)
    (j : ι) : Transcendental k (x j) := by
  let a := i.comp (Algebra.ofId k A)
  let r := eval (Algebra.ofId k (RatFunc k)) (fun _ : ι => RatFunc.X)
  let u := letter k k ι j
  have he : eval a x u = x j := eval_letter _ _ _
  have hr : r u = RatFunc.X := eval_letter _ _ _
  rintro ⟨p, hp, hz⟩
  have h₀ : Polynomial.aeval u p = 0 := by
    have hi : Function.Injective (eval a x) := (h.mono (Algebra.ofId k A)).inverts.injective
    apply hi
    rw [← Polynomial.aeval_algHom_apply, he, hz, map_zero]
  apply (RatFunc.transcendental_X (K := k))
  exact ⟨p, hp, by rw [← hr, Polynomial.aeval_algHom_apply, h₀, map_zero]⟩

/-- A single element is free over k precisely when transcendental over k. -/
theorem free_singleton_iff (k : Type*) [Field k] [Algebra k D] (x : D) :
    FreeLetters (Algebra.ofId k D) (fun _ : Unit => x) ↔ Transcendental k x := by
  refine ⟨fun h => h.transcendental (), fun hx => ?_⟩
  obtain ⟨i, hi⟩ := rational_embedding hx
  suffices h : FreeLetters (Algebra.ofId k (RatFunc k)) (fun _ : Unit => RatFunc.X) by
    have he := (freeLetters_map_iff i _ _).mpr h
    have ha : i.comp (Algebra.ofId k (RatFunc k)) = Algebra.ofId k D := AlgHom.ext i.commutes
    rwa [ha, show i ∘ (fun _ : Unit => RatFunc.X) = (fun _ => x) from funext (fun _ => hi)] at he
  let F := FreeField k k Unit
  obtain ⟨f, hf⟩ := rational_embedding ((freeVar_free k k Unit).transcendental ())
  rw [← freeLetters_map_iff f]
  have ha : f.comp (Algebra.ofId k (RatFunc k)) = freeCoeff k k Unit := by
    apply AlgHom.ext
    intro a
    exact (f.commutes a).trans ((freeCoeff k k Unit).commutes a).symm
  rw [ha, show f ∘ (fun _ : Unit => RatFunc.X) = freeVar k k Unit from funext (fun _ => hf)]
  exact freeVar_free _ _ _

/-- An ordered family of two letters. -/
def pairLetters (x y : D) (b : Bool) : D := if b then y else x

namespace FreeLetters

variable {i : A →ₐ[k] D} {x y : D}

theorem pair_swap (h : FreeLetters i (pairLetters x y)) : FreeLetters i (pairLetters y x) := by
  have e : pairLetters x y ∘ Bool.not = pairLetters y x := by funext b; cases b <;> rfl
  rw [← e]
  exact h.reindex _ (Function.Involutive.injective (show Function.Involutive Bool.not from Bool.not_not))

theorem pair_of_sum (h : FreeLetters i (Sum.elim (fun _ : Unit => x) (fun _ : Unit => y))) :
    FreeLetters i (pairLetters x y) := by
  let e (b : Bool) : Unit ⊕ Unit := if b then .inr () else .inl ()
  have he : Function.Injective e := by
    intro a b
    cases a <;> cases b <;> simp [e]
  have hh := h.reindex e he
  rwa [show Sum.elim (fun _ : Unit => x) (fun _ : Unit => y) ∘ e = pairLetters x y by
    funext b; cases b <;> rfl] at hh

/-- Right multiplication by the other free letter is reversed by
right division in the test substitution. -/
theorem pair_mul_right (h : FreeLetters i (pairLetters x y)) :
    FreeLetters i (pairLetters x (y*x)) := by
  let c := freeCoeff k A Bool
  let z := freeVar k A Bool
  let w := pairLetters (z false) (z true * (z false)⁻¹)
  have hn : z false ≠ 0 := (freeVar_free k A Bool).distinct.2 _
  have hl := linked_letter i c (pairLetters x y) w
  apply FreeLetters.of_linked h.inverts (linked_coeff i c _ w) _ (freeVar_free k A Bool).inverts
  rintro (_ | _)
  · exact hl false
  · have he := (hl true).mul (hl false)
    change Linked _ _ (y*x) (z true * (z false)⁻¹ * z false) at he
    rw [inv_mul_cancel_right₀ hn] at he
    exact he

theorem pair_mul_left (h : FreeLetters i (pairLetters x y)) :
    FreeLetters i (pairLetters x (x*y)) := by
  let c := freeCoeff k A Bool
  let z := freeVar k A Bool
  let w := pairLetters (z false) ((z false)⁻¹ * z true)
  have hn : z false ≠ 0 := (freeVar_free k A Bool).distinct.2 _
  have hl := linked_letter i c (pairLetters x y) w
  apply FreeLetters.of_linked h.inverts (linked_coeff i c _ w) _ (freeVar_free k A Bool).inverts
  rintro (_ | _)
  · exact hl false
  · have he := (hl false).mul (hl true)
    change Linked _ _ (x*y) (z false * ((z false)⁻¹ * z true)) at he
    rw [mul_inv_cancel_left₀ hn] at he
    exact he

/-- A pointwise affine change of letters over a division ring. -/
theorem affine {z : ι → D} (h : FreeLetters i z) (a b d : ι → A)
    (ha : ∀ l, a l ≠ 0) (hb : ∀ l, b l ≠ 0) :
    FreeLetters i (fun l => i (a l) * z l * i (b l) + i (d l)) := by
  let c := freeCoeff k A ι
  let t := freeVar k A ι
  let w (l) := (c (a l))⁻¹ * (t l - c (d l)) * (c (b l))⁻¹
  have hc := linked_coeff i c z w
  have hz := linked_letter i c z w
  apply FreeLetters.of_linked h.inverts hc _ (freeVar_free k A ι).inverts
  intro l
  have he := (((hc (a l)).mul (hz l)).mul (hc (b l))).add (hc (d l))
  have hl : c (a l) * w l * c (b l) + c (d l) = t l := by
    unfold w
    rw [← mul_assoc _ _ (c (b l))⁻¹, inv_mul_cancel_right₀
      ((map_ne_zero_iff c c.toRingHom.injective).mpr (hb l)), mul_inv_cancel_left₀
      ((map_ne_zero_iff c c.toRingHom.injective).mpr (ha l)), sub_add_cancel]
  rw [hl] at he
  exact he

end FreeLetters
end FreeCenter
