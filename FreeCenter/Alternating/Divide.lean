module

public import FreeCenter.Alternating.Reduction

/-! Division on the right, with a unique remainder in a specified
half of the final level of the filtration (`prop:division`(b,c)). -/

@[expose] public section

namespace FreeCenter

open Amalgam MulOpposite

universe u v w

noncomputable section

namespace Alternating

variable {E : Type u} {R : Type v} [DivisionRing E] [Ring R] [Nontrivial R]
  (T : Alternating E R)

variable {n m : ℕ} {i : Bool} {x y : R}

/-- Cancel the specified leading component with a single coefficient. -/
theorem cancel_one (hx : x ∈ T.layer n) (hn : x ∉ T.ending n i)
    (hy : y ∈ T.layer n) : ∃ a : E, y - x * T.base a ∈ T.ending n i := by
  obtain ⟨a,ha⟩ := T.peel n (!i) x hx
  obtain ⟨b,hb⟩ := T.peel n (!i) y hy
  rw [Bool.not_not] at ha hb
  have he : a ≠ 0 := by
    intro he
    rw [he,map_zero,mul_zero,sub_zero] at ha
    exact hn ha
  have ht := T.preserve ha (T.base_mem i (a⁻¹*b))
  rw [sub_mul, mul_assoc (T.word _ _), ← map_mul, mul_inv_cancel_left₀ he] at ht
  exact ⟨a⁻¹*b,by simpa only [sub_sub_sub_cancel_right] using sub_mem hb ht⟩

theorem cancel_end (hx : T.Regular x n) (hy : y ∈ T.ending (n+m+1) i) :
    ∃ a : R, y - x * a ∈ T.layer (n+m) := by
  have hm := T.mul_end hx.1 (T.word_end m i)
  obtain ⟨b,hb⟩ := T.cancel_one (T.regular_word hx (m+1) i).1
    (T.regular_word hx (m+1) i).2 (T.le_layer _ _ hy)
  refine ⟨T.word (m+1) i * T.base b,?_⟩
  rw [← mul_assoc]
  exact T.inter (i := i) (sub_mem hy (T.preserve hm (T.base_mem _ _))) hb

theorem cancel_level (hx : T.Regular x n) (hy : y ∈ T.layer (n+m+1)) :
    ∃ a : R, y - x * a ∈ T.layer (n+m) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := T.join false hy
  obtain ⟨b,hb⟩ := T.cancel_end hx hp
  obtain ⟨c,hc⟩ := T.cancel_end hx hq
  exact ⟨b+c,by rw [mul_add,add_sub_add_comm]; exact add_mem hb hc⟩

theorem reduce (hx : T.Regular x n) (y : R) (i : Bool) :
    ∃ a : R, y - x*a ∈ T.ending n i := by
  obtain ⟨d,hd⟩ := T.finite y
  have he := T.mono (Nat.le_add_left d n) hd
  clear hd
  induction d generalizing y with
  | zero =>
    obtain ⟨a,ha⟩ := T.cancel_one hx.1 (hx.2 i) he
    exact ⟨_,ha⟩
  | succ d ih =>
    obtain ⟨a,ha⟩ := T.cancel_level hx he
    obtain ⟨b,hb⟩ := ih _ ha
    exact ⟨a+b,by rw [mul_add,← sub_sub]; exact hb⟩

/-- Unique quotient and remainder for a normalized divisor. -/
theorem divide (hx : T.Regular x n) (y : R) (i : Bool) :
    ∃! a : R, y - x*a ∈ T.ending n i := by
  obtain ⟨a,ha⟩ := T.reduce hx y i
  refine ⟨a,ha,fun b hb => sub_eq_zero.mp (T.disjoint (i := i) hx ?_)⟩
  rw [mul_sub]
  simpa only [sub_sub_sub_cancel_left] using sub_mem ha hb

/-- The nonzero units are exactly the products from the two factors. -/
theorem factors_top : T.factors = ⊤ := by
  apply top_unique
  intro u _
  obtain ⟨n,v,hv,h⟩ := T.normalize u.ne_zero
  have h₀ : n = 0 := by
    by_contra hn
    have hm : (u : R) * v * (↑(u*v)⁻¹ : R) ∈ T.ending n false := by
      rw [← Units.val_mul,Units.mul_inv]
      exact T.lower (Nat.pos_of_ne_zero hn) false (T.one_layer 0)
    exact ((u*v)⁻¹).ne_zero (T.disjoint h hm)
  have he := h.1
  rw [h₀,T.layer_zero] at he
  have ht : u*v ∈ T.factors := T.factor (i := false) (T.P.le _ he)
  exact (T.factors.mul_mem_cancel_right hv).mp ht

end Alternating
end
end FreeCenter
