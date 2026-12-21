module

public import FreeCenter.Sylvester
public import Mathlib.LinearAlgebra.Matrix.RowCol

/-! Splitting finite matrices by column reduction. This is the matrix
step of the weak algorithm for `base:cohn`. -/

@[expose] public section

namespace FreeCenter

open Matrix

variable {R : Type*} [Ring R] {n m : Type} [Fintype n]

section Pivot

variable [DecidableEq n]

private theorem pivot_mulVec (v w : n → R) (j i : n) :
    ((1 : Matrix n n R).updateCol j v).mulVec w i =
      w i - (1 : Matrix n n R) i j * w j + v i * w j := by
  let T := (1 : Matrix n n R).updateCol j v
  have he : (∑ k ∈ Finset.univ.erase j, T i k * w k) =
      ∑ k ∈ Finset.univ.erase j, (1 : Matrix n n R) i k * w k :=
    Finset.sum_congr rfl fun k hk => by rw [show T i k = _ from updateCol_ne (Finset.mem_erase.mp hk).1]
  change (∑ k, T i k * w k) = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), he,
    show T i j = _ from updateCol_self]
  have h := Finset.sum_erase_add Finset.univ (fun k => (1 : Matrix n n R) i k * w k)
    (Finset.mem_univ j)
  change _ + _ = (1 : Matrix n n R).mulVec w i at h
  rw [Matrix.one_mulVec] at h
  rw [eq_sub_of_add_eq h]

private theorem pivot_inverse (v w : n → R) (j : n) (hj : v j * w j = 1)
    (ho : ∀ i, i ≠ j → w i = -(v i * w j)) :
    (1 : Matrix n n R).updateCol j v * (1 : Matrix n n R).updateCol j w = 1 := by
  rw [mul_updateCol, Matrix.mul_one]
  ext i l
  by_cases hl : l = j
  · subst l
    rw [updateCol_self, pivot_mulVec]
    by_cases hi : i = j
    · subst i; rw [Matrix.one_apply, ite_eq_left rfl, one_mul, sub_self, zero_add, hj]
    · rw [Matrix.one_apply, ite_eq_right hi, zero_mul, sub_zero, ho i hi, neg_add_cancel]
  rw [updateCol_ne hl, updateCol_ne hl]

/-- Replacing column j by a linear combination with a unit in position j
is multiplication by an invertible matrix. -/
theorem pivot_unit (v : n → R) (j : n) (hv : IsUnit (v j)) :
    IsUnit ((1 : Matrix n n R).updateCol j v) := by
  let u : R := ↑hv.unit⁻¹
  let w := fun i => if i = j then u else -(v i * u)
  have he : w j = u := ite_eq_left rfl
  have h₁ : v j * w j = 1 := by rw [he]; exact hv.unit.mul_inv
  have h₂ : w j * v j = 1 := by rw [he]; exact hv.unit.inv_mul
  have h₃ (i : n) (hi : i ≠ j) : w i = -(v i * w j) := by rw [he]; exact ite_eq_right hi
  refine ⟨⟨(1 : Matrix n n R).updateCol j v, (1 : Matrix n n R).updateCol j w,
    pivot_inverse v w j h₁ h₃, pivot_inverse w v j h₂ ?_⟩, rfl⟩
  intro i hi
  rw [h₃ i hi, neg_mul, mul_assoc, h₂, mul_one, neg_neg]

end Pivot

/-- All relations are supported on zero columns. -/
def ReducedColumns (A : Matrix m n R) : Prop :=
  ∀ v : n → R, A.mulVec v = 0 → ∀ j, v j ≠ 0 → ∀ i, A i j = 0

/-- The nonzero columns give a factorization. The other columns of the
change-of-basis matrix generate the kernel. -/
theorem rankSplit_of_reduce
    (reduce : ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n R),
      ∃ U : (Matrix n n R)ˣ, ReducedColumns (A * (U : Matrix n n R))) :
    RankSplit R := by
  classical
  intro m n _ _ A
  obtain ⟨U, hu⟩ := reduce m n A
  let B := A * (U : Matrix n n R)
  let P (j : n) := ¬ ∀ i, B i j = 0
  let p := {j // P j}
  let q := {j // ¬ P j}
  let V : Matrix n n R := ↑U⁻¹
  have huv : (U : Matrix n n R) * V = 1 := U.mul_inv
  have hb : B * V = A := by unfold B; rw [Matrix.mul_assoc, huv, Matrix.mul_one]
  refine ⟨p, q, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [show Fintype.card q = Fintype.card n - Fintype.card p from Fintype.card_subtype_compl P]
    exact (Nat.add_sub_of_le (Fintype.card_subtype_le P)).le
  · refine ⟨B.submatrix id Subtype.val, V.submatrix Subtype.val id, ?_⟩
    ext a b
    have hc := Fintype.sum_subtype_add_sum_subtype P (fun j => B a j * V j b)
    have hz : (∑ j : q, B a j * V j b) = 0 := Finset.sum_eq_zero fun j _ =>
      by rw [not_not.mp j.property a, zero_mul]
    rw [hz, add_zero] at hc
    exact hc.trans (congrArg (fun M : Matrix m n R => M a b) hb)
  · refine ⟨(U : Matrix n n R).submatrix id Subtype.val, ?_⟩
    intro x hx
    let y := V.mulVec x
    have hv : B.mulVec y = 0 := by unfold y; rw [mulVec_mulVec, hb, hx]
    have hz (j : p) : y j = 0 := by
      by_contra hn
      exact j.prop (hu y hv _ hn)
    refine ⟨fun j : q => y j, ?_⟩
    funext a
    have hc := Fintype.sum_subtype_add_sum_subtype P (fun j => (U : Matrix n n R) a j * y j)
    have he : (∑ j : p, (U : Matrix n n R) a j * y j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hz j, mul_zero]
    rw [he, zero_add] at hc
    have hxy : (U : Matrix n n R).mulVec y = x := by unfold y; rw [mulVec_mulVec, huv, one_mulVec]
    exact hc.trans (congrFun hxy a)

/-- A strictly improving pivot for every nonreduced family suffices.
Minimize the total cost in the orbit of invertible changes of columns. -/
theorem rankSplit_of_pivots (cost : ∀ (m : Type) [Fintype m], (m → R) → ℕ)
    (step : ∀ (m n : Type) [Fintype m] [Fintype n] (A : Matrix m n R),
      ¬ ReducedColumns A → ∃ j v, IsUnit (v j) ∧ cost m (A.mulVec v) < cost m (A.col j)) :
    RankSplit R := by
  classical
  apply rankSplit_of_reduce
  intro m n _ _ _ A
  let total (B : Matrix m n R) := ∑ j, cost m (B.col j)
  have ex : ∃ t, ∃ U : (Matrix n n R)ˣ, total (A * (U : Matrix n n R)) = t :=
    ⟨_, 1, rfl⟩
  obtain ⟨U, hu⟩ := Nat.find_spec ex
  refine ⟨U, ?_⟩
  let B := A * (U : Matrix n n R)
  by_contra hn
  obtain ⟨j, v, hv, hl⟩ := step m n B hn
  obtain ⟨V, hV⟩ := pivot_unit v j hv
  have he : total (A * (↑(U * V) : Matrix n n R)) < total B := by
    rw [Units.val_mul, hV, ← Matrix.mul_assoc, mul_updateCol, Matrix.mul_one]
    change total (B.updateCol j (B.mulVec v)) < total B
    have hc (a : n) (ha : a ≠ j) : (B.updateCol j (B.mulVec v)).col a = B.col a :=
      funext fun _ => updateCol_ne ha
    have hj : (B.updateCol j (B.mulVec v)).col j = B.mulVec v := funext fun _ => updateCol_self
    apply Finset.sum_lt_sum
    · intro a _
      by_cases ha : a = j
      · rw [ha, hj]; exact hl.le
      rw [hc _ ha]
    exact ⟨j, Finset.mem_univ _, by rw [hj]; exact hl⟩
  exact he.not_ge (hu.trans_le (Nat.find_min' ex ⟨U * V, rfl⟩))

/-- A length filtration with zero of length zero and nonzero constants
of positive length. -/
structure Length (R : Type*) [Ring R] where
  size : R → ℕ
  zero : size 0 = 0
  pos : ∀ a, a ≠ 0 → 0 < size a
  add : ∀ x y, size (x + y) ≤ max (size x) (size y)

namespace Length

variable (d : Length R)

/-- An additive right transduction with strictly smaller commutation
error. The condition applies to the *left* factor, of arbitrary size. -/
def LowError (f : R →+ R) : Prop :=
  ∀ a b, a ≠ 0 → d.size (a * f b - f (a * b)) < d.size a

def height (m : Type) [Fintype m] (v : m → R) : ℕ := Finset.univ.sup fun i => d.size (v i)

theorem le_height {m : Type} [Fintype m] (v : m → R) (i : m) : d.size (v i) ≤ d.height m v :=
  Finset.le_sup (f := fun a => d.size (v a)) (Finset.mem_univ i)

theorem sum_lt {ι : Type*} (s : Finset ι) (f : ι → R) {k : ℕ} (hk : 0 < k)
    (h : ∀ i ∈ s, d.size (f i) < k) : d.size (∑ i ∈ s, f i) < k := by
  apply Finset.sum_induction f (fun a => d.size a < k) _ _ h
  · intro a b ha hb
    exact (d.add a b).trans_lt (max_lt ha hb)
  · rwa [d.zero]

/-- A right transduction that detects a unit on any nonzero word gives
the weak algorithm. Apply one such map to a relation at a column of
maximal height. All resulting commutation errors have smaller height. -/
theorem rankSplit (detect : ∀ b : R, b ≠ 0 → ∃ f : R →+ R, IsUnit (f b) ∧ d.LowError f) :
    RankSplit R := by
  classical
  apply rankSplit_of_pivots d.height
  intro m n _ _ A hn
  unfold ReducedColumns at hn
  push Not at hn
  obtain ⟨v, hv, j, hj, i, hi⟩ := hn
  let s := Finset.univ.filter (fun j => v j ≠ 0)
  have hj' : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image s (fun a => d.height m (A.col a)) ⟨j, hj'⟩
  have hm : 0 < d.height m (A.col l) :=
    (d.pos _ hi).trans_le ((d.le_height (A.col j) i).trans (hmax _ hj'))
  obtain ⟨f, hf, he⟩ := detect (v l) (Finset.mem_filter.mp hl).2
  refine ⟨l, f ∘ v, hf, (Finset.sup_lt_iff hm).mpr ?_⟩
  intro a _
  let r (j : n) := A a j * f (v j) - f (A a j * v j)
  have hr : A.mulVec (f ∘ v) a = ∑ j, r j := by
    unfold r
    rw [Finset.sum_sub_distrib, ← map_sum, show ∑ j, A a j * v j = 0 from congrFun hv a,
      map_zero, sub_zero]
    rfl
  rw [hr]
  apply d.sum_lt _ r hm
  intro b _
  by_cases hb : v b = 0
  · simpa only [r, hb, map_zero, mul_zero, sub_zero, d.zero] using hm
  by_cases ha : A a b = 0
  · simpa only [r, ha, zero_mul, map_zero, sub_zero, d.zero] using hm
  exact (he _ _ ha).trans_le ((d.le_height (A.col b) a).trans
    (hmax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)))

end Length

end FreeCenter
