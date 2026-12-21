module

public import FreeCenter.Amalgam.Filtration

/-! Exhaustive filtrations and a column cost for `base:cohn`.
A column with a definite final factor at its first level costs less
than a mixed column of the same height. -/

@[expose] public section

namespace FreeCenter.Amalgam

variable {R : Type*} [Ring R] {n m : Type}

/-- Union of a chain in the form needed for stage arguments. -/
def stages (X : ℕ → AddSubgroup (n → R)) (h : Monotone X) : AddSubgroup (n → R) where
  carrier := {x | ∃ d, x ∈ X d}
  zero_mem' := ⟨0, zero_mem _⟩
  add_mem' := by
    rintro x y ⟨d, hx⟩ ⟨e, hy⟩
    exact ⟨max d e, add_mem (h (le_max_left _ _) hx) (h (le_max_right _ _) hy)⟩
  neg_mem' := by rintro x ⟨d, hx⟩; exact ⟨d, neg_mem hx⟩

namespace Pair

variable (P : Pair R)

/-- An increasing sequence with both multiplication steps contains
every column supported on the admitted basis vectors. -/
theorem reaches [Fintype n] [DecidableEq n]
    (X : ℕ → AddSubgroup (n → R)) (mono : Monotone X)
    (step : ∀ d i, extend (P.side i) (X d) ≤ X (d+1)) (x : n → R)
    (hx : ∀ j, x j ≠ 0 → ∃ d, (Pi.single j (1 : R) : n → R) ∈ X d) :
    ∃ d, x ∈ X d := by
  let L := stages X mono
  have stable (a : R) (y) (hy : y ∈ L) : y ▷ a ∈ L := by
    induction a using P.induction generalizing y with
    | mem i a ha =>
      obtain ⟨d, hd⟩ := hy
      exact ⟨d + 1, step d i (mem_extend hd ha)⟩
    | add a b ha hb => rw [right_add]; exact L.add_mem (ha y hy) (hb y hy)
    | neg a ha => rw [right_neg]; exact L.neg_mem (ha y hy)
    | mul a b ha hb => rw [right_mul]; exact hb _ (ha _ hy)
  have he : x = ∑ j, (Pi.single j (1 : R) : n → R) ▷ x j := by
    simp only [single_right]
    funext j
    rw [Finset.sum_apply]
    exact (Fintype.sum_pi_single j x).symm
  change x ∈ L
  rw [he]
  refine L.sum_mem fun j _ => ?_
  by_cases hj : x j = 0
  · rw [hj, right_zero]; exact L.zero_mem
  exact stable _ _ (hx j hj)

variable [Fintype m]

theorem finite_height (x : m → R) : ∃ d, x ∈ P.layer m d := by
  classical
  exact P.reaches _ (P.layer_mono m) (fun d i => P.end_le m (d+1) i) x
    (fun _ _ => ⟨0, supported_single trivial⟩)

open Classical in
noncomputable def height (x : m → R) : ℕ := Nat.find (P.finite_height x)

theorem at_height (x : m → R) : x ∈ P.layer m (P.height x) := by
  classical
  exact Nat.find_spec (P.finite_height x)

theorem height_le {x : m → R} {d : ℕ} (h : x ∈ P.layer m d) : P.height x ≤ d := by
  classical
  exact Nat.find_min' (P.finite_height x) h

open Classical in
/-- Zero has its own cost. The two positive costs per level distinguish
an unmixed top from one with both final factors. -/
noncomputable def cost (x : m → R) : ℕ :=
  if x = 0 then 0
  else if ∃ i, x ∈ P.endLayer m (P.height x) i then 2 * P.height x + 1
  else 2 * P.height x + 2

theorem cost_le {x : m → R} {d : ℕ} (hx : x ∈ P.layer m d) : P.cost x ≤ 2*d+2 := by
  have := P.height_le hx
  unfold cost
  split_ifs <;> omega

theorem cost_le_end {x : m → R} {d : ℕ} {i : Bool} (hx : x ∈ P.endLayer m d i) :
    P.cost x ≤ 2*d+1 := by
  have hd := P.height_le (P.end_le m d i hx)
  by_cases he : P.height x = d
  · have hi : ∃ j, x ∈ P.endLayer m (P.height x) j := ⟨i, he.symm ▸ hx⟩
    unfold cost
    rw [ite_eq_left hi]
    split <;> omega
  unfold cost
  split_ifs <;> omega

/-- A new column of side i at level d+1. -/
def Pure (d : ℕ) (i : Bool) (x : m → R) : Prop :=
  x ∈ P.endLayer m (d+1) i ∧ x ∉ P.layer m d

/-- A new column that belongs to neither side separately. At level zero
these are precisely the nonzero columns over K. -/
def Mixed (d : ℕ) (x : m → R) : Prop :=
  x ∈ P.layer m d ∧ ∀ i, x ∉ P.endLayer m d i

omit [Fintype m] in
theorem pure_ne {d : ℕ} {i : Bool} {x : m → R} (h : P.Pure d i x) : x ≠ 0 :=
  fun he => h.2 (he.symm ▸ zero_mem _)

omit [Fintype m] in
theorem mixed_ne {d : ℕ} {x : m → R} (h : P.Mixed d x) : x ≠ 0 :=
  fun he => h.2 false (he.symm ▸ zero_mem _)

theorem cost_pure {x : m → R} {d : ℕ} {i : Bool} (hx : P.Pure d i x) :
    P.cost x = 2*(d+1)+1 := by
  have he : P.height x = d+1 := le_antisymm (P.height_le (P.end_le m _ i hx.1))
    (Nat.succ_le_of_lt (lt_of_not_ge (fun h => hx.2 (P.layer_mono m h (P.at_height x)))))
  unfold cost
  rw [ite_eq_right (P.pure_ne hx), he, ite_eq_left (show ∃ j, x ∈ P.endLayer m (d+1) j from ⟨i, hx.1⟩)]

theorem cost_mixed {x : m → R} {d : ℕ} (hx : P.Mixed d x) : P.cost x = 2*d+2 := by
  have he : P.height x = d := by
    refine le_antisymm (P.height_le hx.1) (le_of_not_gt fun h => ?_)
    exact hx.2 false (P.end_mono _ false (Nat.succ_le_of_lt h)
      (P.le_end_succ _ _ _ (P.at_height x)))
  unfold cost
  rw [ite_eq_right (P.mixed_ne hx), he, ite_eq_right (not_exists.mpr hx.2)]

theorem classify {x : m → R} (hn : x ≠ 0) : (∃ d i, P.Pure d i x) ∨ ∃ d, P.Mixed d x := by
  have he := P.at_height x
  by_cases hx : ∃ i, x ∈ P.endLayer m (P.height x) i
  · obtain ⟨i, hi⟩ := hx
    cases h : P.height x with
    | zero => rw [h] at hi; exact (hn (AddSubgroup.mem_bot.mp hi)).elim
    | succ d =>
      rw [h] at hi
      exact Or.inl ⟨d, i, hi, fun hd => by have := P.height_le hd; omega⟩
  exact Or.inr ⟨_, he, not_exists.mp hx⟩

end Pair
end FreeCenter.Amalgam
