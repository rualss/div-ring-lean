module

public import FreeCenter.Alternating.Layers

/-! The two top components and strict growth for `prop:division`. -/

@[expose] public section

namespace FreeCenter

open Amalgam MulOpposite

universe u v w

noncomputable section

namespace Alternating

variable {E : Type u} {R : Type v} [DivisionRing E] [Ring R] [Nontrivial R]
  (T : Alternating E R)

variable {n m : ℕ} {i : Bool} {x y : R}

theorem peel_end (ih : ∀ j, ∀ a ∈ T.layer n, ∃ b,
    a - T.word n j * T.base b ∈ T.ending n (!j))
    (h : x ∈ T.ending (n+1) i) : ∃ a, x - T.word (n+1) i * T.base a ∈ T.layer n := by
  apply T.ending_induction (C := fun z => ∃ a, z - T.word (n+1) i * T.base a ∈ T.layer n)
    _ _ _ _ h
  · intro a ha b hb
    obtain ⟨c,hc⟩ := ih (!i) a ha
    rw [Bool.not_not] at hc
    obtain ⟨d,e,he⟩ := T.split_right i ((T.P.side i).mul_mem (T.base_mem _ c) hb)
    have h₁ := T.le_layer _ _ (T.preserve hc hb)
    rw [sub_mul,mul_assoc,he,mul_add,← mul_assoc _ (T.s i)] at h₁
    refine ⟨e,?_⟩
    rw [word,← sub_add_cancel (a*b) (T.word n (!i) * T.base d + T.word n (!i) * T.s i * T.base e),
      ← add_assoc,add_sub_cancel_right]
    exact add_mem h₁ (T.scale (T.word_height _ _).1 _)
  · exact ⟨0,by simp⟩
  · rintro a b ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,by rw [map_add,mul_add,add_sub_add_comm]; exact add_mem hc hd⟩
  · rintro a ⟨c,hc⟩
    exact ⟨-c,by rw [map_neg,mul_neg,neg_sub_neg,← neg_sub]; exact neg_mem hc⟩

theorem peel (n i) (x) (hx : x ∈ T.layer n) :
    ∃ a, x - T.word n i * T.base a ∈ T.ending n (!i) := by
  induction n generalizing x i with
  | zero =>
    rw [T.layer_zero] at hx
    obtain ⟨a,ha⟩ := T.as_base hx
    exact ⟨a,by rw [word, one_mul,ha,sub_self]; exact zero_mem _⟩
  | succ n ih =>
    obtain ⟨y,hy,z,hz,rfl⟩ := T.join i hx
    obtain ⟨a,ha⟩ := T.peel_end ih hy
    refine ⟨a,?_⟩
    rw [add_sub_right_comm]
    exact add_mem (T.le_ending _ _ ha) hz

theorem peel_last (h : x ∈ T.ending (n+1) i) :
    ∃ a, x - T.word (n+1) i * T.base a ∈ T.layer n := T.peel_end (T.peel n) h

/-- A nonzero scalar (degree zero) or both possible leading words at
the chosen positive degree. -/
def Regular (x : R) (n : ℕ) := x ∈ T.layer n ∧ ∀ j, x ∉ T.ending n j

omit [Nontrivial R] in
theorem Regular.ne {T : Alternating E R} (h : T.Regular x n) : x ≠ 0 :=
  fun hx => h.2 false (hx ▸ zero_mem _)

omit [Nontrivial R] in
theorem Regular.degree {T : Alternating E R} (h : T.Regular x n) (hm : x ∈ T.layer m) :
    n ≤ m := le_of_not_gt fun h' => h.2 false (T.lower h' false hm)

omit [Nontrivial R] in
theorem mul_layer (hx : x ∈ T.layer n) (hy : y ∈ T.layer m) : x*y ∈ T.layer (n+m) := by
  induction m generalizing y with
  | zero =>
    rw [T.layer_zero] at hy
    obtain ⟨a,rfl⟩ := T.as_base hy
    exact T.scale hx a
  | succ m ih =>
    have he (j) (y) (h : y ∈ T.ending (m+1) j) : x*y ∈ T.ending (n+m+1) j := by
      apply T.ending_induction (C := fun z => x*z ∈ T.ending (n+m+1) j) _ _ _ _ h
      · intro a ha b hb
        rw [← mul_assoc]
        exact T.append (ih ha) hb
      · rw [mul_zero]; exact zero_mem _
      · intro a b ha hb; rw [mul_add]; exact add_mem ha hb
      · intro a ha; rw [mul_neg]; exact neg_mem ha
    obtain ⟨a,ha,b,hb,rfl⟩ := T.join false hy
    rw [mul_add]
    exact add_mem (T.le_layer _ _ (he _ _ ha)) (T.le_layer _ _ (he _ _ hb))

omit [Nontrivial R] in
theorem mul_end (hx : x ∈ T.layer n) (hy : y ∈ T.ending (m+1) i) :
    x*y ∈ T.ending (n+m+1) i := by
  apply T.ending_induction (C := fun z => x*z ∈ T.ending (n+m+1) i) _ _ _ _ hy
  · intro a ha b hb
    rw [← mul_assoc]
    exact T.append (T.mul_layer hx ha) hb
  · rw [mul_zero]; exact zero_mem _
  · intro a b ha hb; rw [mul_add]; exact add_mem ha hb
  · intro a ha; rw [mul_neg]; exact neg_mem ha

theorem regular_word (h : T.Regular x n) (m i) :
    x*T.word m i ∈ T.layer (n+m) ∧ x*T.word m i ∉ T.ending (n+m) (!i) := by
  induction m generalizing i with
  | zero => rw [word,mul_one]; exact ⟨h.1,h.2 _⟩
  | succ m ih =>
    obtain ⟨ha,hb⟩ := ih (!i)
    rw [Bool.not_not] at hb
    rw [word,← mul_assoc]
    exact ⟨T.le_layer _ i (T.append ha (T.mem _)), T.grow ha hb (T.mem _) (T.outside _)⟩

end Alternating
end
end FreeCenter
