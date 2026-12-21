module

public import FreeCenter.Hughes.SignedWords
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.Order.Group.Defs

/-! A bi-invariant linear order on an arbitrary free group
(`rem:L537`). Compare Magnus coefficients by degree and within
each degree in a well-order. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


namespace Magnus

variable {α : Type*} [DecidableEq α]

local notation "Func" => List α → ℤ

theorem length_order (α : Type*) :
    ∃ _ : LinearOrder (List α), WellFoundedLT (List α) ∧
      ∀ x y : List α, x.length < y.length → x < y := by
  classical
  let _ : LinearOrder (List α) := linearOrderOfSTO WellOrderingRel
  let _ : WellFoundedLT (List α) := WellOrderingRel.isWellOrder.wf
  let f (w : List α) := toLex (w.length,w)
  have hi : Function.Injective f := fun _ _ h => congrArg (fun x => (ofLex x).2) h
  exact ⟨LinearOrder.lift' f hi, WellFounded.onFun (f := f) wellFounded_lt,
    fun x y h => Prod.Lex.left x y h⟩

section Compare

variable [LinearOrder (List α)] [WellFoundedLT (List α)]
  (h : ∀ x y : List α, x.length < y.length → x < y)

def earlier (f g : Func) := toLex f < toLex g

omit [DecidableEq α] [WellFoundedLT (List α)] in
/-- Adding the same linear expression in strictly earlier coordinates
to each coordinate preserves the lexicographic comparison. -/
theorem triangular (L : (Func) → (Func))
    (hl : ∀ (f g : Func) (x : List α), (∀ y < x, f y = g y) →
      L f x - L g x = f x - g x)
    {f g : Func} (he : earlier f g) : earlier (L f) (L g) := by
  obtain ⟨x,hx,hlt⟩ := he
  change f x < g x at hlt
  change ∀ y < x, f y = g y at hx
  refine ⟨x,?_,?_⟩
  · intro y hy
    exact sub_eq_zero.mp ((hl _ _ y (fun z hz => hx z (lt_trans hz hy))).trans
      (sub_eq_zero.mpr (hx _ hy)))
  · change L f x < L g x
    have := hl f g x hx
    omega

include h
omit [WellFoundedLT (List α)] in
theorem earlier_left (a : α) {f g : Func} (he : earlier f g) :
    earlier (plus a f) (plus a g) := by
  refine triangular _ ?_ he
  intro u v x hx
  cases x with
  | nil => rfl
  | cons b w =>
    have hh := hx w (h _ _ (by simp))
    rw [plus,plus,hh,add_sub_add_right_eq_sub]

omit [WellFoundedLT (List α)] in
theorem earlier_right (a : α) {f g : Func} (he : earlier f g) :
    earlier (right a f) (right a g) := by
  refine triangular _ ?_ he
  intro u v x hx
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b _ =>
    have hh := hx w (h _ _ (by simp))
    rw [right_append,right_append,hh,add_sub_add_right_eq_sub]

@[instance_reducible] def order : LinearOrder (FreeGroup α) :=
  LinearOrder.lift' (fun g => toLex (coeff g)) (toLex.injective.comp injective)

theorem ordered :
    let _ := order (α := α)
    MulLeftStrictMono (FreeGroup α) ∧ MulRightStrictMono (FreeGroup α) := by
  let _ := order (α := α)
  have both (z : FreeGroup α) :
      StrictMono (z * ·) ∧ StrictMono (· * z) := by
    induction z using FreeGroup.induction_on with
    | one => simp; exact strictMono_id
    | of a =>
      constructor
      · intro x y he
        change earlier (coeff _) (coeff _)
        rw [coeff_left,coeff_left]
        exact earlier_left h a he
      · intro x y he
        change earlier (coeff _) (coeff _)
        rw [coeff_right,coeff_right]
        exact earlier_right h a he
    | inv_of a ih =>
      constructor
      · intro x y he
        apply ih.1.lt_iff_lt.mp
        simpa using he
      · intro x y he
        apply ih.2.lt_iff_lt.mp
        simpa using he
    | mul x y hx hy =>
      exact ⟨by simpa only [Function.comp_def,mul_assoc] using hx.1.comp hy.1,
        by simpa only [Function.comp_def,mul_assoc] using hy.2.comp hx.2⟩
  exact ⟨⟨fun z _ _ he => (both z).1 he⟩,⟨fun z _ _ he => (both z).2 he⟩⟩

end Compare

theorem biorder (G : Type*) [Group G] [IsFreeGroup G] :
    ∃ _ : LinearOrder G, MulLeftStrictMono G ∧ MulRightStrictMono G := by
  classical
  obtain ⟨lo,hw,h⟩ := length_order (IsFreeGroup.Generators G)
  let _ := order (α := IsFreeGroup.Generators G)
  obtain ⟨hl,hr⟩ := ordered h
  let e := (IsFreeGroup.basis G).repr
  let _ := LinearOrder.lift' e e.injective
  refine ⟨inferInstance,⟨?_⟩,⟨?_⟩⟩
  · intro a b c he
    change e (_*_) < e (_*_)
    rw [map_mul,map_mul]
    exact mul_lt_mul_right (show e b < e c from he) _
  · intro a b c he
    change e (_*_) < e (_*_)
    rw [map_mul,map_mul]
    exact mul_lt_mul_left (show e b < e c from he) _

end Magnus
end Hughes
end
end FreeCenter
