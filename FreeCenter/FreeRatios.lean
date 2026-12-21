module

public import FreeCenter.FreeFinite

/-! The diagonal entries and reversible step-two substitutions in
`lem:params`, lines 608–615. -/

@[expose] public section

namespace FreeCenter

/-- Solve dⱼ dⱼ₊₂⁻¹ = zⱼ by simultaneous recursion in both directions
from a pair of initial values. This avoids any endpoint restriction. -/
theorem step_two_ratios {G : Type*} [Group G] (z : ℤ → G) :
    ∃ d : ℤ → G, ∀ j, d j * (d (j+2))⁻¹ = z j := by
  let f (n : ℤ) (p : G × G) := (p.2, (z n)⁻¹ * p.1)
  let g (n : ℤ) (p : G × G) := (z (n-1) * p.2, p.1)
  let w (n : ℤ) := Int.inductionOn' (motive := fun _ => G × G) n 0 (1,1)
    (fun n _ => f n) (fun n _ => g n)
  have he (n : ℤ) : w (n+1) = f n (w n) := by
    rcases le_or_gt 0 n with h | h
    · exact Int.inductionOn'_add_one h
    · have h' : w (n+1-1) = g (n+1) (w (n+1)) := Int.inductionOn'_sub_one (by omega)
      rw [add_sub_cancel_right] at h'
      conv_rhs => rw [h']
      simp [f, g]
  refine ⟨fun n => (w n).1, fun j => ?_⟩
  have hh : (w (j+2)).1 = (z j)⁻¹ * (w j).1 := by
    rw [show j+2 = j+1+1 by omega, he, he]
  dsimp only
  rw [hh, mul_inv_rev, inv_inv, mul_inv_cancel_left]

variable {k A D G ι : Type*} [Field k] [DivisionRing A] [DivisionRing D]
  [Algebra k A] [Algebra k D]

namespace FreeLetters

/-- For a fixed position x, each difference hⱼ,ₓ hⱼ,ₑ₍ᵢ₎⁻¹ uses a
distinct second position. Set hⱼ,ₓ = 1 in the test substitution, and
solve for all the other values using the preceding recursion. -/
theorem diagonal_ratios {a : A →ₐ[k] D} {h : ℤ × G → D} (hh : FreeLetters a h)
    (x : G) (e : ι → G) (he : Function.Injective e) (hne : ∀ i, e i ≠ x) :
    FreeLetters a (fun p : ι × ℤ =>
      (h (p.2,x) * (h (p.2,e p.1))⁻¹) * (h (p.2+2,x) * (h (p.2+2,e p.1))⁻¹)⁻¹) := by
  classical
  let c := freeCoeff k A (ι × ℤ)
  let z := freeVar k A (ι × ℤ)
  let u (i : ι) (j : ℤ) := Units.mk0 _ ((freeVar_free k A (ι × ℤ)).distinct.2 (i,j))
  choose d hd using fun i => step_two_ratios (u i)
  let index (p : ι × ℤ) := (p.2,e p.1)
  have hi : Function.Injective index := fun _ _ h =>
    Prod.ext (he (congrArg Prod.snd h)) (congrArg Prod.fst h)
  let v (p : ι × ℤ) := (d p.1 p.2)⁻¹
  let w := Function.extend index v (fun _ => 1)
  let t (p : ℤ × G) := (w p : FreeField k A (ι × ℤ))
  have ht (i : ι) (j : ℤ) : t (j,e i) = (↑(d i j)⁻¹ : FreeField k A (ι × ℤ)) :=
    congrArg Units.val (hi.extend_apply v (fun _ => 1) (i,j))
  have ht₀ (j : ℤ) : t (j,x) = 1 := by
    have ho : ¬∃ p, index p = (j,x) := by
      rintro ⟨p, hp⟩
      exact hne _ (congrArg Prod.snd hp)
    unfold t w
    rw [Function.extend_apply' _ _ _ ho]
    rfl
  let I := (LetterRing.eval a h).toRingHom
  let J := (LetterRing.eval c t).toRingHom
  have step (i : ι) (j : ℤ) :
      Linked I J (h (j,x) * (h (j,e i))⁻¹) (d i j) := by
    have h₁ := linked_letter a c h t (j,x)
    have h₂ := (linked_letter a c h t (j,e i)).inv_of_specialization hh.inverts (w _).ne_zero
    have := h₁.mul h₂
    rwa [ht₀, ht, one_mul, Units.val_inv_eq_inv_val, inv_inv] at this
  apply FreeLetters.of_linked hh.inverts (linked_coeff a c h t) _ (freeVar_free k A (ι × ℤ)).inverts
  rintro ⟨i,j⟩
  have heq : (d i j : FreeField k A (ι × ℤ)) * (d i (j+2) : FreeField k A (ι × ℤ))⁻¹ = z (i,j) := by
    rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, hd]
    rfl
  have h' := (step i j).mul ((step i (j+2)).inv_of_specialization hh.inverts (d i _).ne_zero)
  rw [heq] at h'
  exact h'

end FreeLetters
end FreeCenter
