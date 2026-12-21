module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.Ring.Subring.Basic

/-! The ring coproduct over an arbitrary common ring (`base:cohn`,
`lem:amalgam`). We take the free ℤ-algebra only as a presentation.
No commutation with the amalgamating ring is imposed. -/

@[expose] public section

namespace FreeCenter.Amalgam

variable {K A B : Type*} [Ring K] [Ring A] [Ring B] (f : K →+* A) (g : K →+* B)

local notation "L" => fun a : A => FreeAlgebra.ι ℤ (Sum.inl a : A ⊕ B)
local notation "J" => fun b : B => FreeAlgebra.ι ℤ (Sum.inr b : A ⊕ B)

/-- Exactly the two sets of ring laws and the required identifications. -/
inductive Rel : FreeAlgebra ℤ (A ⊕ B) → FreeAlgebra ℤ (A ⊕ B) → Prop where
  | left_zero : Rel (L 0) 0
  | left_one : Rel (L 1) 1
  | left_add (a b : A) : Rel (L (a + b)) (L a + L b)
  | left_mul (a b : A) : Rel (L (a * b)) (L a * L b)
  | right_zero : Rel (J 0) 0
  | right_one : Rel (J 1) 1
  | right_add (a b : B) : Rel (J (a + b)) (J a + J b)
  | right_mul (a b : B) : Rel (J (a * b)) (J a * J b)
  | identify (c : K) : Rel (L (f c)) (J (g c))

/-- The presented ring A ∗_K B. -/
abbrev Product := RingQuot (Rel f g)

local notation "π" => RingQuot.mkRingHom (Rel f g)

def left : A →+* Product f g where
  toFun a := π (L a)
  map_zero' := (RingQuot.mkRingHom_rel (.left_zero : Rel f g _ _)).trans (map_zero π)
  map_one' := (RingQuot.mkRingHom_rel (.left_one : Rel f g _ _)).trans (map_one π)
  map_add' a b := (RingQuot.mkRingHom_rel (.left_add a b : Rel f g _ _)).trans (map_add π _ _)
  map_mul' a b := (RingQuot.mkRingHom_rel (.left_mul a b : Rel f g _ _)).trans (map_mul π _ _)

def rightMap : B →+* Product f g where
  toFun a := π (J a)
  map_zero' := (RingQuot.mkRingHom_rel (.right_zero : Rel f g _ _)).trans (map_zero π)
  map_one' := (RingQuot.mkRingHom_rel (.right_one : Rel f g _ _)).trans (map_one π)
  map_add' a b := (RingQuot.mkRingHom_rel (.right_add a b : Rel f g _ _)).trans (map_add π _ _)
  map_mul' a b := (RingQuot.mkRingHom_rel (.right_mul a b : Rel f g _ _)).trans (map_mul π _ _)

theorem identify (c : K) : left f g (f c) = rightMap f g (g c) :=
  RingQuot.mkRingHom_rel (.identify c : Rel f g _ _)

theorem identify_hom : (left f g).comp f = (rightMap f g).comp g := RingHom.ext (identify f g)

/-- Multiplication and addition of elements of the two factors suffice. -/
@[elab_as_elim]
theorem induction {P : Product f g → Prop}
    (l : ∀ a, P (left f g a)) (r : ∀ b, P (rightMap f g b))
    (mul : ∀ a b, P a → P b → P (a*b)) (add : ∀ a b, P a → P b → P (a+b))
    (x : Product f g) : P x := by
  obtain ⟨z, rfl⟩ := RingQuot.mkRingHom_surjective (Rel f g) x
  induction z using FreeAlgebra.induction with
  | grade0 c =>
    rw [show algebraMap ℤ (FreeAlgebra ℤ (A ⊕ B)) c = (c : FreeAlgebra ℤ (A ⊕ B)) from rfl, map_intCast, ← map_intCast (left f g)]
    exact l _
  | grade1 v => cases v with
    | inl a => exact l a
    | inr b => exact r b
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

theorem generate : Subring.closure ((left f g).range ∪ ((rightMap f g).range : Set (Product f g))) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using induction f g with
  | l a => exact Subring.subset_closure (Or.inl ⟨a, rfl⟩)
  | r b => exact Subring.subset_closure (Or.inr ⟨b, rfl⟩)
  | add a b ha hb => exact add_mem ha hb
  | mul a b ha hb => exact mul_mem ha hb

variable {f g} {S : Type*} [Ring S]

theorem hom_ext {u v : Product f g →+* S}
    (hl : ∀ a, u (left f g a) = v (left f g a))
    (hr : ∀ b, u (rightMap f g b) = v (rightMap f g b)) : u = v := by
  apply RingHom.ext
  intro x
  induction x using induction f g with
  | l a => exact hl _
  | r b => exact hr _
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]

/-- Lift two unital homomorphisms agreeing on K. -/
def lift (a : A →+* S) (b : B →+* S) (h : ∀ c, a (f c) = b (g c)) : Product f g →+* S :=
  RingQuot.lift ⟨(FreeAlgebra.lift ℤ (Sum.elim a b)).toRingHom, by
    intro x y he
    cases he <;> simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, FreeAlgebra.lift_ι_apply,
      Sum.elim_inl, Sum.elim_inr, map_zero, map_one, map_add, map_mul, h]⟩

@[simp] theorem lift_left (a : A →+* S) (b : B →+* S) (h : ∀ c, a (f c) = b (g c)) (x : A) :
    lift a b h (left f g x) = a x := by
  change lift a b h (π (L x)) = _
  rw [lift, RingQuot.lift_mkRingHom_apply]
  exact FreeAlgebra.lift_ι_apply (Sum.elim a b) (Sum.inl x)

@[simp] theorem lift_right (a : A →+* S) (b : B →+* S) (h : ∀ c, a (f c) = b (g c)) (x : B) :
    lift a b h (rightMap f g x) = b x := by
  change lift a b h (π (J x)) = _
  rw [lift, RingQuot.lift_mkRingHom_apply]
  exact FreeAlgebra.lift_ι_apply (Sum.elim a b) (Sum.inr x)

/-- Universal property of the amalgam in rings. -/
theorem coproduct (a : A →+* S) (b : B →+* S) (h : a.comp f = b.comp g) :
    ∃! F : Product f g →+* S, F.comp (left f g) = a ∧ F.comp (rightMap f g) = b := by
  have he (c) : a (f c) = b (g c) := DFunLike.congr_fun h c
  refine ⟨lift a b he, ⟨RingHom.ext (lift_left a b he), RingHom.ext (lift_right a b he)⟩, ?_⟩
  rintro F ⟨hl, hr⟩
  exact hom_ext (fun x => (DFunLike.congr_fun hl x).trans (lift_left a b he x).symm)
    (fun x => (DFunLike.congr_fun hr x).trans (lift_right a b he x).symm)

end FreeCenter.Amalgam
