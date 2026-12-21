module

public import FreeCenter.Amalgam.Projection

/-! Separating right actions in an amalgam of division rings
(`base:cohn`). The right action on a pair of columns is changed by
an additive shear on just one of the two factors. -/

@[expose] public section

namespace FreeCenter.Amalgam

universe u

/-- Two generating division subrings over K. The last field is the
special case of the coproduct property required for the rank proof. -/
structure Pair (R : Type u) [Ring R] where
  K : Subring R
  side : Bool → Subring R
  div : ∀ a : K, IsUnit a ∨ a = 0
  le : ∀ i, K ≤ side i
  units : ∀ i a, a ∈ side i → a ≠ 0 → IsUnit a
  gen : Subring.closure ((side false : Set R) ∪ (side true : Set R)) = ⊤
  glue : ∀ (i : Bool) {Q : Type u} [Ring Q] (f g : R →+* Q),
    (∀ a ∈ K, f a = g a) →
    ∃ F : R →+* Q, (∀ a ∈ side i, F a = f a) ∧ ∀ a ∈ side (!i), F a = g a

variable {R : Type u} [Ring R] {n m : Type}

namespace Pair

variable (P : Pair R)

theorem induction {Q : R → Prop} (mem : ∀ i, ∀ a ∈ P.side i, Q a)
    (add : ∀ a b, Q a → Q b → Q (a+b)) (neg : ∀ a, Q a → Q (-a))
    (mul : ∀ a b, Q a → Q b → Q (a*b)) (a : R) : Q a := by
  have ha : a ∈ Subring.closure ((P.side false : Set R) ∪ (P.side true : Set R)) :=
    by rw [P.gen]; exact Subring.mem_top _
  induction ha using Subring.closure_induction with
  | mem a ha => exact ha.elim (mem false a) (mem true a)
  | zero => exact mem false _ (zero_mem _)
  | one => exact mem false _ (one_mem _)
  | add a b _ _ ha hb => exact add a b ha hb
  | neg a _ ha => exact neg a ha
  | mul a b _ _ ha hb => exact mul a b ha hb

open MulOpposite

local notation "V" => (m → R)
local notation "W" => (n → R)
local notation "EndOp" => (AddMonoid.End (V × W))ᵐᵒᵖ

/-- Simultaneous right multiplication on two columns, conjugated by
(x,y) ↦ (x,y+p(x)). -/
def shear (p : V →+ W) : R →+* EndOp where
  toFun a := op (AddMonoidHom.mk' (fun z : V × W =>
    (z.1 ▷ a, (z.2 + p z.1) ▷ a - p (z.1 ▷ a))) (by
      intro x y
      apply Prod.ext
      · exact add_right _ _ _
      · simp only [Prod.fst_add, Prod.snd_add, map_add, add_right]
        abel))
  map_zero' := by
    apply unop_injective
    apply AddMonoidHom.ext
    intro x
    change (x.1 ▷ (0 : R), (x.2 + p x.1) ▷ (0 : R) - p (x.1 ▷ (0 : R))) = (0, 0)
    simp
  map_one' := by
    apply unop_injective
    apply AddMonoidHom.ext
    intro x
    change (x.1 ▷ (1 : R), (x.2 + p x.1) ▷ (1 : R) - p (x.1 ▷ (1 : R))) = x
    simp
  map_add' a b := by
    apply unop_injective
    apply AddMonoidHom.ext
    intro x
    apply Prod.ext
    · exact right_add _ _ _
    · change (x.2 + p x.1) ▷ (a+b) - p (x.1 ▷ (a+b)) =
        ((x.2 + p x.1) ▷ a - p (x.1 ▷ a)) + ((x.2 + p x.1) ▷ b - p (x.1 ▷ b))
      rw [right_add, right_add, map_add, sub_add_sub_comm]
  map_mul' a b := by
    apply unop_injective
    apply AddMonoidHom.ext
    intro x
    apply Prod.ext
    · exact right_mul _ _ _
    · change (x.2 + p x.1) ▷ (a*b) - p (x.1 ▷ (a*b)) =
        ((x.2 + p x.1) ▷ a - p (x.1 ▷ a) + p (x.1 ▷ a)) ▷ b - p (x.1 ▷ a ▷ b)
      rw [sub_add_cancel, right_mul, right_mul]

theorem shear_apply (p : V →+ W) (a : R) (z : V × W) :
    (shear p a).unop z = (z.1 ▷ a, (z.2 + p z.1) ▷ a - p (z.1 ▷ a)) := rfl

theorem shear_zero (a : R) (z : V × W) :
    (shear (0 : V →+ W) a).unop z = (z.1 ▷ a, z.2 ▷ a) := by
  simp [shear_apply]

theorem shear_agree (p : V →+ W) (hp : Respects P.K p) (a : R) (ha : a ∈ P.K) :
    shear p a = shear (0 : V →+ W) a := by
  apply unop_injective
  apply AddMonoidHom.ext
  intro x
  refine (shear_apply p a x).trans (Eq.trans ?_ (shear_zero a x).symm)
  rw [add_right, hp _ _ ha, add_sub_cancel_right]

private theorem end_add {M : Type*} [AddCommGroup M] (a b : AddMonoid.End M) (z : M) :
    (a + b) z = a z + b z := rfl
private theorem end_neg {M : Type*} [AddCommGroup M] (a : AddMonoid.End M) (z : M) :
    (-a) z = -a z := rfl
private theorem end_mul {M : Type*} [AddCommGroup M] (a b : AddMonoid.End M) (z : M) :
    (a * b) z = a (b z) := rfl

private theorem shear_fst (F : R →+* EndOp) (i : Bool)
    (p : V →+ W) (hf : ∀ a ∈ P.side i, F a = shear p a)
    (hg : ∀ a ∈ P.side (!i), F a = shear (0 : V →+ W) a)
    (a : R) (z : V × W) : ((F a).unop z).1 = z.1 ▷ a := by
  induction a using P.induction generalizing z with
  | mem l a ha =>
    by_cases h : l = i
    · subst l; rw [hf a ha, shear_apply]
    have he : l = !i := by cases i <;> cases l <;> simp_all
    subst l
    rw [hg a ha, shear_zero]
  | add a b ha hb =>
    rw [map_add, unop_add, end_add, Prod.fst_add, ha, hb, right_add]
  | neg a ha =>
    rw [map_neg, unop_neg, end_neg, Prod.fst_neg, ha, right_neg]
  | mul a b ha hb =>
    rw [map_mul, unop_mul, end_mul, hb, ha, right_mul]

variable [Fintype m] [DecidableEq m]

/-- Derive an additive map d vanishing on the coordinate vectors.
It is linear on the second side and d+p is linear on the first. -/
theorem separate (i : Bool) (p : V →+ W) (hp : Respects P.K p) :
    ∃ d : V →+ W, (∀ a, d (Pi.single a 1) = 0) ∧
      Respects (P.side i) (d + p) ∧ Respects (P.side (!i)) d := by
  obtain ⟨F, hf, hg⟩ := P.glue i _ _ (P.shear_agree p hp)
  let e (a : m) : V × W := (Pi.single a 1, 0)
  let L : V →+ V × W := AddMonoidHom.mk' (fun y => ∑ a, (F (y a)).unop (e a)) (by
    intro x y
    simp only [Pi.add_apply, map_add, unop_add, end_add, Finset.sum_add_distrib])
  have hl (x : V) : (L x).1 = x := by
    change (∑ a, (F (x a)).unop (e a)).1 = x
    rw [Prod.fst_sum]
    simp only [P.shear_fst F i p hf hg, e, single_right]
    funext a
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single a x
  have hr (x : V) (a : R) : L (x ▷ a) = (F a).unop (L x) := by
    change ∑ j, (F (x j * a)).unop (e j) = (F a).unop (∑ j, (F (x j)).unop (e j))
    simp only [map_mul, unop_mul, end_mul, map_sum]
  let d : V →+ W := (AddMonoidHom.snd V W).comp L
  refine ⟨d, ?_, ?_, ?_⟩
  · intro j
    have he : L (Pi.single j 1) = e j := by
      change ∑ a, (F ((Pi.single j (1 : R) : V) a)).unop (e a) = _
      rw [Finset.sum_eq_single j, Pi.single_eq_same, map_one, unop_one]
      · rfl
      · intro a _ ha
        rw [Pi.single_eq_of_ne ha, map_zero, unop_zero]
        rfl
      · simp
    change (L _).2 = _
    rw [he]
  · intro x a ha
    change (L (x ▷ a)).2 + p (x ▷ a) = ((L x).2 + p x) ▷ a
    rw [hr, hf _ ha, shear_apply, hl, sub_add_cancel]
  · intro x a ha
    change (L (x ▷ a)).2 = (L x).2 ▷ a
    rw [hr, hg _ ha, shear_zero]

end Pair
end FreeCenter.Amalgam
