module

public import FreeCenter.Alternating.Leading

/-! Reduction by units in the two factors, and growth of products
after normalization, `prop:division`, lines 812–829. -/

@[expose] public section

namespace FreeCenter

open Amalgam MulOpposite

universe u v w

noncomputable section

namespace Alternating

variable {E : Type u} {R : Type v} [DivisionRing E] [Ring R] [Nontrivial R]
  (T : Alternating E R)

variable {n m : ℕ} {i : Bool} {x y : R}

def factors : Subgroup Rˣ := Subgroup.closure {u | ∃ j, (u : R) ∈ T.P.side j}

omit [Nontrivial R] in
theorem factor {u : Rˣ} (hu : (u : R) ∈ T.P.side i) : u ∈ T.factors :=
  Subgroup.subset_closure ⟨i,hu⟩

/-- Absorb the two coefficients at the end of the unique leading word
into one unit. All other terms stay below the old degree. -/
theorem shorten_side (hx : x ∈ T.ending (n+1) i) :
    ∃ u : Rˣ, (u : R) ∈ T.P.side i ∧ x*(u : R) ∈ T.layer n := by
  obtain ⟨a,ha⟩ := T.peel_last hx
  obtain ⟨b,hb⟩ := T.peel n (!i) _ ha
  rw [Bool.not_not, word, mul_assoc, sub_sub, ← mul_add] at hb
  let t := T.s i * T.base a + T.base b
  change x - T.word n (!i) * t ∈ T.ending n i at hb
  by_cases ht : t = 0
  · rw [ht, mul_zero, sub_zero] at hb
    exact ⟨1,one_mem _,by rw [Units.val_one,mul_one]; exact T.le_layer _ _ hb⟩
  have hm : t ∈ T.P.side i := add_mem (mul_mem (T.mem _) (T.base_mem _ _)) (T.base_mem _ _)
  obtain ⟨c,hc,he,he'⟩ := T.inverse _ _ hm ht
  have hh := T.le_layer _ _ (T.preserve hb hc)
  rw [sub_mul,mul_assoc,he,mul_one] at hh
  exact ⟨⟨c,t,he',he⟩,hc,
    (sub_add_cancel _ _ : x*c - T.word n (!i) + _ = _ ) ▸
      add_mem hh (T.word_height _ _).1⟩


theorem shorten (hx : x ∈ T.ending (n+1) i) :
    ∃ u ∈ T.factors, x*(u : R) ∈ T.layer n := by
  obtain ⟨u,hu,he⟩ := T.shorten_side hx
  exact ⟨_, T.factor (i := i) hu, he⟩

theorem normal_le (hx : x ≠ 0) (h : x ∈ T.layer n) :
    ∃ m ≤ n, ∃ u ∈ T.factors, T.Regular (x*u) m := by
  induction n generalizing x with
  | zero =>
    exact ⟨0,le_rfl,1,one_mem _,by
      rw [Units.val_one,mul_one]
      exact ⟨h,fun j => by rw [ending_zero]; exact hx⟩⟩
  | succ n ih =>
    by_cases hn : ∀ i, x ∉ T.ending (n+1) i
    · exact ⟨_,le_rfl,1,one_mem _,by rw [Units.val_one,mul_one]; exact ⟨h,hn⟩⟩
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    obtain ⟨u,hu,he⟩ := T.shorten hi
    have hz : x * (u : R) ≠ 0 := by
      intro hz
      exact hx (by simpa using congrArg (· * (↑u⁻¹ : R)) hz)
    obtain ⟨m,hm,v,hv,h⟩ := ih hz he
    exact ⟨m,hm.trans (Nat.le_succ _),u*v,mul_mem hu hv,by rw [Units.val_mul,← mul_assoc]; exact h⟩

theorem normalize (hx : x ≠ 0) : ∃ m, ∃ u ∈ T.factors, T.Regular (x*u) m := by
  obtain ⟨n,h⟩ := T.finite x
  obtain ⟨m,_,u,hu,he⟩ := T.normal_le hx h
  exact ⟨m,u,hu,he⟩

omit [Nontrivial R] in
theorem mul_ending (hx : x ∈ T.layer n) (hy : y ∈ T.ending m i) :
    x*y ∈ T.ending (n+m) i := by
  cases m with
  | zero =>
    rw [ending_zero,AddSubgroup.mem_bot] at hy
    rw [hy,mul_zero]; exact zero_mem _
  | succ m => exact T.mul_end hx hy

theorem strict (hx : T.Regular x n) (hy : y ∈ T.layer m) (hn : y ∉ T.ending m i) :
    x*y ∉ T.ending (n+m) i := by
  obtain ⟨a,ha⟩ := T.peel m (!i) y hy
  rw [Bool.not_not] at ha
  have hh : a ≠ 0 := by
    intro he
    rw [he,map_zero,mul_zero,sub_zero] at ha
    exact hn ha
  intro he
  have ht := T.mul_ending hx.1 ha
  rw [mul_sub] at ht
  have h := sub_mem he ht
  rw [sub_sub_cancel,← mul_assoc] at h
  have h' := T.preserve h (T.base_mem _ a⁻¹)
  rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hh,map_one,mul_one] at h'
  have := (T.regular_word hx m (!i)).2
  rw [Bool.not_not] at this
  exact this h'

theorem Regular.mul {T : Alternating E R} (hx : T.Regular x n) (hy : T.Regular y m) :
    T.Regular (x*y) (n+m) :=
  ⟨T.mul_layer hx.1 hy.1,fun j => T.strict hx hy.1 (hy.2 j)⟩

theorem cancel_degree (hx : T.Regular x n) (hl : x*y ∈ T.layer (n+m)) :
    y ∈ T.layer m := by
  obtain ⟨d,hd⟩ := T.finite y
  induction d with
  | zero => exact T.mono (Nat.zero_le _) hd
  | succ d ih =>
    by_cases hh : d+1 ≤ m
    · exact T.mono hh hd
    have he (j) : y ∈ T.ending (d+1) j := by
      by_contra hn
      exact T.strict hx hd hn (T.lower (by omega) j hl)
    exact ih (T.inter (he false) (he _))

theorem disjoint (hx : T.Regular x n) (he : x*y ∈ T.ending n i) : y = 0 := by
  have hy : y ∈ T.layer 0 := T.cancel_degree (m := 0) hx (T.le_layer _ _ he)
  by_contra hn
  exact T.strict hx hy (i := i) (by rwa [ending_zero,AddSubgroup.mem_bot]) he

include T in
/-- The nonzero elements have no right annihilator. -/
theorem no_zero (hx : x ≠ 0) (h : x*y = 0) : y = 0 := by
  obtain ⟨m,u,_,hu⟩ := T.normalize hx
  have he : x * u * ((↑u⁻¹ : R)*y) ∈ T.ending m false := by
    rw [mul_assoc,Units.mul_inv_cancel_left,h]
    exact zero_mem _
  have hh := T.disjoint hu he
  simpa using congrArg ((u : R) * ·) hh

end Alternating
end
end FreeCenter
