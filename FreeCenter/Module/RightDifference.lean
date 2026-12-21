module

public import FreeCenter.Limit.Difference
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Group.Units.Opposite

/-! Right-coefficient shift equations for `prop:module`(d).
The left-coefficient conclusion of `prop:limit` suffices. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


namespace DifferenceClosed

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E] {σ : E ≃ₐ[k] E}

theorem order_one (h : DifferenceClosed σ) (x : E) :
    ∃ b : Eˣ, σ b - b = x := by
  let p := fun i : Fin (1+1) => if i = 0 then (-1 : E) else 1
  obtain ⟨b,hb⟩ := h 1 (by decide) p x (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) one_ne_zero)
  rw [Fin.sum_univ_succ,Fin.sum_univ_one] at hb
  exact ⟨b,by simpa [p,sub_eq_neg_add] using hb⟩

/-- After multiplying the right coefficients by g, a left equation
for g makes the weighted terminal sum vanish. -/
theorem multiplier (h : DifferenceClosed σ) (n : ℕ) (p : ℕ → E)
    (h₀ : p 0 ≠ 0) (hn : p (n+1) ≠ 0) :
    ∃ (g : Eˣ) (b : ℕ → E),
      b 0 = -(p 0*g) ∧ (∀ j, b (j+1) = σ (b j) - p (j+1)*g) ∧ b (n+1) = 0 := by
  let a := fun j : Fin (n+2) => (σ ^ j.val) (p (n+1-j.val))
  have ha : a 0 * a (Fin.last (n+1)) ≠ 0 := by
    apply mul_ne_zero
    · simpa [a] using hn
    · simp only [a, Fin.val_last, Nat.sub_self]
      exact (map_ne_zero_iff _ (σ ^ (n+1)).injective).mpr h₀
  obtain ⟨g,hg⟩ := h (n+1) (Nat.succ_pos _) a 0 ha
  let b (m : ℕ) := -(∑ j ∈ Finset.range (m+1), (σ ^ j) (p (m-j)*g))
  refine ⟨g,b,by simp [b],?_,?_⟩
  · intro j
    unfold b
    rw [Finset.sum_range_succ',map_neg,map_sum]
    simp only [Nat.succ_sub_succ_eq_sub,pow_succ',AlgEquiv.mul_apply,Nat.sub_zero,pow_zero,
      AlgEquiv.one_apply,neg_add,sub_eq_add_neg,add_comm]
  · unfold b
    rw [← Fin.sum_univ_eq_sum_range,neg_eq_zero]
    simpa only [a,map_mul] using hg

theorem telescope (n : ℕ) (p b : ℕ → E) (g x : E)
    (h₀ : b 0 = -(p 0*g)) (hs : ∀ j, b (j+1) = σ (b j) - p (j+1)*g)
    (hn : b (n+1) = 0) :
    (∑ j ∈ Finset.range (n+2), (σ ^ j) x * p j) * g =
      σ (∑ j ∈ Finset.range (n+1), (σ ^ j) x * b j) -
       ∑ j ∈ Finset.range (n+1), (σ ^ j) x * b j := by
  let u := fun j : ℕ => (σ ^ j) x * b j
  have he (j) : (σ ^ (j+1)) x * p (j+1) * g = σ (u j) - u (j+1) := by
    unfold u
    rw [hs,map_mul,pow_succ',AlgEquiv.mul_apply,mul_sub,sub_sub_cancel,mul_assoc]
  have h : (∑ j ∈ Finset.range (n+1), u (j+1)) + u 0 =
      ∑ j ∈ Finset.range (n+1), u j := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ]
    simp [u,hn]
  have hh : (σ ^ (0 : ℕ)) x * p 0 * g = -(u 0) := by
    unfold u; rw [h₀,mul_neg,neg_neg,mul_assoc]
  rw [Finset.sum_mul,Finset.sum_range_succ',hh]
  simp only [he]
  rw [Finset.sum_sub_distrib,← map_sum,← sub_eq_add_neg,sub_sub,h]

/-- All orders over the right. At positive order the prescribed
right-hand side is allowed to be zero. -/
theorem right (h : DifferenceClosed σ) (n : ℕ) (p : ℕ → E) (x : E)
    (h₀ : p 0 ≠ 0) (hn : p n ≠ 0) (hx : n = 0 → x ≠ 0) :
    ∃ y : Eˣ, ∑ j ∈ Finset.range (n+1), (σ ^ j) y * p j = x := by
  induction n generalizing p x with
  | zero =>
    exact ⟨Units.mk0 _ (mul_ne_zero (hx rfl) (inv_ne_zero h₀)),by simp [inv_mul_cancel_right₀ h₀]⟩
  | succ n ih =>
    obtain ⟨g,b,hb,hs,hz⟩ := h.multiplier n p h₀ hn
    have ha : b 0 ≠ 0 := by rw [hb]; exact neg_ne_zero.mpr (mul_ne_zero h₀ g.ne_zero)
    have ht : b n ≠ 0 := by
      intro he
      rw [hs,he,map_zero,zero_sub,neg_eq_zero] at hz
      exact mul_ne_zero hn g.ne_zero hz
    obtain ⟨a,he⟩ := h.order_one (x*g)
    obtain ⟨y,hy⟩ := ih b a ha ht (fun _ => a.ne_zero)
    refine ⟨y,mul_right_cancel₀ g.ne_zero ?_⟩
    rw [telescope n p b _ _ hb hs hz,hy,he]

open MulOpposite

theorem opposite (h : DifferenceClosed σ) : DifferenceClosed (AlgEquiv.op σ) := by
  intro m hm p q hp
  let f (j : ℕ) := if hj : j < m+1 then (p ⟨j,hj⟩).unop else 0
  have hf (j : Fin (m+1)) : f j.val = (p j).unop := by
    simp only [f,j.isLt,↓reduceDIte,Fin.eta]
  have hz : f 0 ≠ 0 := by
    rw [show f 0 = _ from hf 0]
    exact fun he => left_ne_zero_of_mul hp (congrArg op he)
  have he : f m ≠ 0 := by
    rw [show f m = _ from hf (Fin.last _)]
    exact fun he => right_ne_zero_of_mul hp (congrArg op he)
  obtain ⟨y,hy⟩ := h.right m f q.unop hz he (by omega)
  let z := Units.opEquiv.symm (op y)
  have hy' (j : ℕ) : ((AlgEquiv.op σ ^ j) z).unop = (σ^j) y := by
    induction j with
    | zero => rw [pow_zero,pow_zero,AlgEquiv.one_apply,AlgEquiv.one_apply]; rfl
    | succ j ih =>
      rw [pow_succ',pow_succ',AlgEquiv.mul_apply,AlgEquiv.mul_apply]
      exact congrArg σ ih
  refine ⟨z,unop_injective ?_⟩
  rw [← Fin.sum_univ_eq_sum_range] at hy
  change opAddEquiv.symm _ = _
  rw [map_sum]
  exact (Finset.sum_congr rfl fun j _ => (congrArg₂ (· * ·) (hy' j.val) (hf j).symm)).trans hy

end DifferenceClosed
end
end FreeCenter
