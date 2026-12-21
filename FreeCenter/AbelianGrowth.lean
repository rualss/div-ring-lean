module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! A finite-support doubling estimate for the Ore argument
in `aux:fractions`. No finite generation or countability of the
commutative monoid is required. -/

@[expose] public section

namespace FreeCenter

open scoped Pointwise

namespace AbelianGrowth

private theorem large_exponent (k : ℕ) : (2*k+3)*k < 2^(2*k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+2 = 2*k+2+2 by omega, pow_add]
    cases k with
    | zero => decide
    | succ k => nlinarith

theorem poly_lt_pow (k : ℕ) : ∃ n : ℕ, (n+1)^k < 2^n := by
  let n := 2^(2*k+2)
  have he : n+1 ≤ 2^(2*k+3) := by
    rw [pow_succ]
    have hn : 0 < n := Nat.pow_pos (by decide)
    unfold n at *
    omega
  refine ⟨n, (Nat.pow_le_pow_left he k).trans_lt ?_⟩
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (large_exponent k)

variable {G : Type*} [CommMonoid G] [DecidableEq G]

/-- A box of words with each exponent bounded by n. Repetitions in the
evaluation can only improve the cardinality estimate. -/
def box (s : Finset G) (n : ℕ) : Finset G :=
  ∏ g ∈ s, (Finset.range (n+1)).image (fun i => g^i)

theorem one_mem (s : Finset G) (n : ℕ) : 1 ∈ box s n := by
  induction s using Finset.induction_on with
  | empty => simp [box]
  | @insert a s ha ih =>
    rw [box, Finset.prod_insert ha]
    exact Finset.mem_mul.mpr ⟨1, Finset.mem_image.mpr ⟨0, by simp, pow_zero _⟩, 1, ih, one_mul _⟩

theorem card_le (s : Finset G) (n : ℕ) : (box s n).card ≤ (n+1)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [box]
  | @insert a s ha ih =>
    rw [box, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact Finset.card_mul_le.trans
      (Nat.mul_le_mul (Finset.card_image_le.trans (Finset.card_range _).le) ih)

theorem mono (s : Finset G) (n : ℕ) : box s n ⊆ box s (n+1) := by
  induction s using Finset.induction_on with
  | empty => simp [box]
  | @insert a s ha ih =>
    rw [box, box, Finset.prod_insert ha, Finset.prod_insert ha]
    exact Finset.mul_subset_mul (Finset.image_mono _ (Finset.range_mono (Nat.le_succ _))) ih

theorem box_mul (s : Finset G) (n : ℕ) : box s n * s ⊆ box s (n+1) := by
  intro x hx
  obtain ⟨y, hy, a, ha, rfl⟩ := Finset.mem_mul.mp hx
  have he (m) : box s m = (Finset.range (m+1)).image (fun i => a^i) * box (s.erase a) m := by
    unfold box
    exact (Finset.mul_prod_erase _ _ ha).symm
  rw [he] at hy ⊢
  obtain ⟨_, hb, z, hz, rfl⟩ := Finset.mem_mul.mp hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  rw [mul_right_comm, ← pow_succ]
  apply Finset.mul_mem_mul _ (mono _ _ hz)
  exact Finset.mem_image.mpr ⟨j+1, Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj)), rfl⟩

/-- A finite nonempty T with strictly less than double as many
possible product indices. -/
theorem doubling (s : Finset G) : ∃ t : Finset G, (t*s).card < t.card + t.card := by
  by_contra! h
  have he (n : ℕ) : 2^n ≤ (box s n).card := by
    induction n with
    | zero => exact Finset.card_pos.mpr ⟨1, one_mem _ _⟩
    | succ n ih =>
      rw [pow_succ, Nat.mul_two]
      exact (Nat.add_le_add ih ih).trans ((h _).trans (Finset.card_le_card (box_mul s n)))
  obtain ⟨n, hn⟩ := poly_lt_pow s.card
  exact hn.not_ge ((he n).trans (card_le s n))

end AbelianGrowth
end FreeCenter
