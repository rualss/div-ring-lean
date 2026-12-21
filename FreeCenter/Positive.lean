module

public import Mathlib.Algebra.Group.Subgroup.Basic

/-! Positive generation in §§1 and 5. All products in a semigroup closure are nonempty. -/

@[expose] public section

namespace FreeCenter

variable {G : Type*} [Group G]

/-- The positive relation labelled `word` in Theorem 2. -/
def WordRelation (y z : G) : Prop :=
  y * z ^ 8 * y ^ 3 * z ^ 2 * y ^ 3 * z ^ 4 * y * z ^ 2 = 1

/-- A positive relation starting with y and ending with z supplies both inverses. -/
theorem closure_pair_of_relation {y z w : G}
    (hw : w ∈ Subsemigroup.closure ({y, z} : Set G)) (h : y * w * z = 1) :
    Subsemigroup.closure ({y, z} : Set G) =
      (Subgroup.closure ({y, z} : Set G)).toSubmonoid.toSubsemigroup := by
  let S := Subsemigroup.closure ({y, z} : Set G)
  have hy : y ∈ S := Subsemigroup.subset_closure (by simp)
  have hz : z ∈ S := Subsemigroup.subset_closure (by simp)
  have h1 : (1 : G) ∈ S := h ▸ (mul_mem (mul_mem hy hw) hz : y * w * z ∈ S)
  have hy' : y⁻¹ ∈ S := by
    rw [inv_eq_of_mul_eq_one_right ((mul_assoc y w z).symm.trans h)]
    exact mul_mem hw hz
  have hz' : z⁻¹ ∈ S := by
    rw [inv_eq_of_mul_eq_one_left h]
    exact mul_mem hy hw
  refine le_antisymm (Subsemigroup.closure_le.mpr Subgroup.subset_closure) ?_
  intro x hx
  change x ∈ Subgroup.closure ({y, z} : Set G) at hx
  suffices x ∈ S ∧ x⁻¹ ∈ S from this.1
  induction hx using Subgroup.closure_induction with
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact ⟨hy, hy'⟩
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact ⟨hz, hz'⟩
  | one => exact ⟨h1, by simpa using h1⟩
  | mul a b _ _ ha hb =>
    exact ⟨mul_mem ha.1 hb.1, by rw [mul_inv_rev]; exact mul_mem hb.2 ha.2⟩
  | inv a _ ha => exact ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

/-- Group-theoretic implication in `lem:word`. Obtaining the relation for the
constructed units is a separate obligation of §5. -/
theorem WordRelation.closures {y z : G} (h : WordRelation y z) :
    Subsemigroup.closure ({y, z} : Set G) =
      (Subgroup.closure ({y, z} : Set G)).toSubmonoid.toSubsemigroup ∧
    Subsemigroup.closure ({y, z ^ 2} : Set G) =
      (Subgroup.closure ({y, z ^ 2} : Set G)).toSubmonoid.toSubsemigroup := by
  have hs : y * (z ^ 2) ^ 4 * y ^ 3 * z ^ 2 * y ^ 3 * (z ^ 2) ^ 2 * y * z ^ 2 = 1 := by
    rw [← pow_mul, ← pow_mul]
    exact h
  constructor
  · have hy : y ∈ Subsemigroup.closure ({y, z} : Set G) := Subsemigroup.subset_closure (by simp)
    have hz : z ∈ Subsemigroup.closure ({y, z} : Set G) := Subsemigroup.subset_closure (by simp)
    apply closure_pair_of_relation (w := z ^ 8 * y ^ 3 * z ^ 2 * y ^ 3 * z ^ 4 * y * z)
    · simp only [pow_succ, pow_zero, one_mul]
      repeat' first | exact hy | exact hz | apply mul_mem
    · simpa only [WordRelation, pow_succ, pow_zero, one_mul, mul_assoc] using h
  · generalize z ^ 2 = s at hs ⊢
    have hy : y ∈ Subsemigroup.closure ({y, s} : Set G) := Subsemigroup.subset_closure (by simp)
    have hs' : s ∈ Subsemigroup.closure ({y, s} : Set G) := Subsemigroup.subset_closure (by simp)
    apply closure_pair_of_relation (w := s ^ 4 * y ^ 3 * s * y ^ 3 * s ^ 2 * y)
    · simp only [pow_succ, pow_zero, one_mul]
      repeat' first | exact hy | exact hs' | apply mul_mem
    · simpa only [mul_assoc] using hs

end FreeCenter
