module

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Order.Ring.Int

/-! The Magnus action on integral word coefficients. This gives
a bi-invariant order in arbitrary rank for `rem:L537`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


namespace Magnus

variable {α : Type*} [DecidableEq α]

local notation "Func" => List α → ℤ

/-- Multiplication on the left by 1 + a. -/
def plus (a : α) (f : Func) : Func
  | [] => f []
  | b::w => f (b::w) + if a = b then f w else 0

def minus (a : α) (f : Func) : Func
  | [] => f []
  | b::w => f (b::w) - if a = b then minus a f w else 0

def step (a : α) : Equiv.Perm (Func) where
  toFun := plus a
  invFun := minus a
  left_inv f := by
    funext w
    induction w with
    | nil => rfl
    | cons b w ih => simp only [minus, plus, ih, add_sub_cancel_right]
  right_inv f := by
    funext w
    cases w with
    | nil => rfl
    | cons b w => simp only [minus, plus, sub_add_cancel]

def right (a : α) (f : Func) (w : List α) := plus a (f ∘ List.reverse) w.reverse

theorem right_append (a b : α) (f : Func) (w : List α) :
    right a f (w++[b]) = f (w++[b]) + if a = b then f w else 0 := by
  simp [right,plus]

theorem commute (a b : α) (f : Func) :
    step a (right b f) = right b (step a f) := by
  funext w
  change plus a (right b f) w = right b (plus a f) w
  induction w using List.bidirectionalRec with
  | nil => rfl
  | singleton x =>
    change right b f ([]++[x]) + (if a = x then f [] else 0) = right b (plus a f) ([]++[x])
    rw [right_append,right_append]
    simp only [List.nil_append, plus]
    omega
  | cons_append x w y _ =>
    rw [plus, ← List.cons_append, right_append, right_append, right_append]
    simp only [List.cons_append,plus]
    split <;> split <;> omega

/-- The Magnus action and the series of the identity. -/
def act : FreeGroup α →* Equiv.Perm (Func) := FreeGroup.lift step

def delta : Func
  | [] => 1
  | _::_ => 0

def coeff (g : FreeGroup α) : Func := act g delta

theorem act_of (a : α) : act (FreeGroup.of a) = step a := FreeGroup.lift_apply_of

theorem commute_all (g : FreeGroup α) (a : α) (f : Func) :
    act g (right a f) = right a (act g f) := by
  induction g using FreeGroup.induction_on generalizing f with
  | one => rw [map_one]; rfl
  | of b => rw [act_of,commute]
  | inv_of b ih =>
    apply (act (FreeGroup.of b)).injective
    rw [ih,map_inv]
    simp
  | mul x y hx hy =>
    rw [map_mul,Equiv.Perm.mul_apply,hy,hx,Equiv.Perm.mul_apply]

theorem delta_step (a : α) : step a delta = right a delta := by
  funext w
  change plus a delta w = _
  induction w using List.bidirectionalRec with
  | nil => rfl
  | singleton b =>
    change _ = right a delta ([]++[b])
    rw [right_append]; rfl
  | cons_append x w y _ =>
    rw [← List.cons_append, right_append]
    cases w <;> simp [plus,delta]

theorem coeff_left (a : α) (g : FreeGroup α) :
    coeff (FreeGroup.of a * g) = plus a (coeff g) := by rw [coeff,map_mul,act_of]; rfl

theorem coeff_right (a : α) (g : FreeGroup α) :
    coeff (g * FreeGroup.of a) = right a (coeff g) := by
  rw [coeff,map_mul,act_of,Equiv.Perm.mul_apply,delta_step,commute_all]; rfl

theorem coeff_one : coeff (1 : FreeGroup α) = delta := by rw [coeff,map_one]; rfl

end Magnus
end Hughes
end
end FreeCenter
