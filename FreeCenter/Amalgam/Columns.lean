module

public import FreeCenter.ColumnReduction
public import Mathlib.Algebra.Ring.Subring.Basic

/-! Right spans of columns for the free product over a division subring
(`base:cohn`). We use additive subgroups to display explicitly which
factor acts on the right at each step. -/

@[expose] public section

namespace FreeCenter.Amalgam

open Matrix

variable {R : Type*} [Ring R] {n m : Type}

/-- Coordinatewise multiplication on the right. -/
def right (x : n → R) (a : R) : n → R := MulOpposite.op a • x

scoped infixl:73 " ▷ " => FreeCenter.Amalgam.right

@[simp] theorem right_apply (x : n → R) (a : R) (j : n) :
    (x ▷ a) j = x j * a := rfl

theorem right_mul (x : n → R) (a b : R) : x ▷ (a * b) = x ▷ a ▷ b := by
  ext j
  exact (mul_assoc _ _ _).symm

@[simp] theorem right_one (x : n → R) : x ▷ 1 = x := funext fun _ => mul_one _
@[simp] theorem right_zero (x : n → R) : x ▷ 0 = 0 := funext fun _ => mul_zero _
@[simp] theorem zero_right (a : R) : (0 : n → R) ▷ a = 0 := funext fun _ => zero_mul _
theorem add_right (x y : n → R) (a : R) : (x + y) ▷ a = x ▷ a + y ▷ a :=
  funext fun _ => add_mul _ _ _
theorem sub_right (x y : n → R) (a : R) : (x - y) ▷ a = x ▷ a - y ▷ a :=
  funext fun _ => sub_mul _ _ _
theorem neg_right (x : n → R) (a : R) : (-x) ▷ a = -(x ▷ a) := funext fun _ => neg_mul _ _
theorem right_add (x : n → R) (a b : R) : x ▷ (a+b) = x ▷ a + x ▷ b :=
  funext fun _ => mul_add _ _ _
theorem right_neg (x : n → R) (a : R) : x ▷ (-a) = -(x ▷ a) := funext fun _ => mul_neg _ _

theorem mulVec_right [Fintype n] (T : Matrix m n R) (x : n → R) (a : R) :
    T.mulVec (x ▷ a) = T.mulVec x ▷ a := Matrix.mulVec_smul T _ x

theorem single_right [DecidableEq n] (i : n) (r : R) :
    (Pi.single i (1 : R) : n → R) ▷ r = Pi.single i r := by
  funext a
  simp [Pi.single_apply, ite_mul]

/-- Stability under the indicated subring, with no centrality hypothesis. -/
def Stable (S : Subring R) (X : AddSubgroup (n → R)) : Prop :=
  ∀ x ∈ X, ∀ a ∈ S, x ▷ a ∈ X

/-- Adjoin all right multiples by the indicated factor. -/
def extend (S : Subring R) (X : AddSubgroup (n → R)) : AddSubgroup (n → R) :=
  AddSubgroup.closure {z | ∃ x ∈ X, ∃ a ∈ S, x ▷ a = z}

variable {S K : Subring R} {X Y : AddSubgroup (n → R)}

theorem Stable.restrict (h : Stable S X) (hk : K ≤ S) : Stable K X :=
  fun x hx a ha => h x hx a (hk ha)

theorem Stable.sup (h : Stable S X) (h' : Stable S Y) : Stable S (X ⊔ Y) := by
  intro z hz a ha
  obtain ⟨x, hx, y, hy, rfl⟩ := AddSubgroup.mem_sup.mp hz
  rw [add_right]
  exact AddSubgroup.mem_sup.mpr ⟨_, h _ hx a ha, _, h' _ hy a ha, rfl⟩

theorem Stable.bot (S : Subring R) : Stable S (⊥ : AddSubgroup (n → R)) := by
  intro x hx a _
  rw [AddSubgroup.mem_bot.mp hx, zero_right]
  exact zero_mem _

theorem mem_extend {x : n → R} (hx : x ∈ X) {a : R} (ha : a ∈ S) : x ▷ a ∈ extend S X :=
  AddSubgroup.subset_closure ⟨x, hx, a, ha, rfl⟩

theorem le_extend (S : Subring R) (X : AddSubgroup (n → R)) : X ≤ extend S X :=
  fun _ hx => by simpa only [right_one] using mem_extend hx S.one_mem

theorem extend_mono (S : Subring R) (h : X ≤ Y) : extend S X ≤ extend S Y := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨_, hx, _, ha, rfl⟩
  exact mem_extend (h hx) ha

theorem extend_stable (S : Subring R) (X : AddSubgroup (n → R)) : Stable S (extend S X) := by
  intro x hx a ha
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨z, hz, b, hb, rfl⟩ := hy
    rw [← right_mul]
    exact mem_extend hz (S.mul_mem hb ha)
  | zero => rw [zero_right]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_right]; exact add_mem hy hz
  | neg y _ hy => rw [neg_right]; exact neg_mem hy

theorem extend_le (hy : Stable S Y) (h : X ≤ Y) : extend S X ≤ Y := by
  apply (AddSubgroup.closure_le Y).mpr
  rintro _ ⟨_, hx, _, ha, rfl⟩
  exact hy _ (h hx) _ ha

/-- Coefficient columns on a specified subset, with entries in S. -/
def supported (S : Subring R) (P : n → Prop) : AddSubgroup (n → R) where
  carrier := {x | ∀ i, x i ≠ 0 → P i ∧ x i ∈ S}
  zero_mem' := fun _ h => (h rfl).elim
  add_mem' := by
    intro x y hx hy j h
    change x j + y j ≠ 0 at h
    change P j ∧ x j + y j ∈ S
    by_cases h₁ : x j = 0
    · rw [h₁, zero_add] at h ⊢
      exact hy j h
    by_cases h₂ : y j = 0
    · rw [h₂, add_zero]; exact hx j h₁
    exact ⟨(hx j h₁).1, S.add_mem (hx j h₁).2 (hy j h₂).2⟩
  neg_mem' := by
    intro x hx j h
    obtain ⟨hj, he⟩ := hx j (neg_ne_zero.mp h)
    exact ⟨hj, S.neg_mem he⟩

theorem supported_stable (P : n → Prop) : Stable S (supported S P) := by
  intro x hx a ha j h
  obtain ⟨hj, he⟩ := hx j (fun hz => h (by rw [right_apply, hz, zero_mul]))
  exact ⟨hj, S.mul_mem he ha⟩

theorem supported_single [DecidableEq n] {P : n → Prop} {j : n} (hj : P j) :
    (Pi.single j (1 : R) : n → R) ∈ supported S P := by
  intro i hi
  by_cases h : i = j
  · subst i; exact ⟨hj, by simp⟩
  exact (hi (Pi.single_eq_of_ne h _)).elim

/-- A column satisfying a support constraint maps into the span of
the corresponding columns of T over S. -/
theorem supported_image [Fintype n] {T : Matrix m n R} {P : n → Prop}
    {Z : AddSubgroup (m → R)} (hz : Stable S Z)
    (ht : ∀ j, P j → T.col j ∈ Z) {x : n → R} (hx : x ∈ supported S P) : T.mulVec x ∈ Z := by
  have he : T.mulVec x = ∑ j, T.col j ▷ x j := by
    funext a
    rw [Finset.sum_apply]
    rfl
  rw [he]
  refine Z.sum_mem fun j _ => ?_
  by_cases hn : x j = 0
  · rw [hn, right_zero]; exact zero_mem _
  exact hz _ (ht j (hx j hn).1) _ (hx j hn).2

end FreeCenter.Amalgam
