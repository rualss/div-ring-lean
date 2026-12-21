module

public import FreeCenter.Graph.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.SetTheory.Cardinal.Free

/-! The free abelian group on nonedges and the permutation alphabet
of `aux:shifts`, lines 1195–1204. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Graph


open Multiplicative

variable (S : Set ℕ)

abbrev Nonedge := {p : Side × Side // ¬ edge S p.1 p.2}
abbrev Edge := {p : Side × Side // edge S p.1 p.2}
abbrev Lambda := Multiplicative (Nonedge S →₀ ℤ)

theorem free : Module.Free ℤ (Additive (Lambda S)) :=
  inferInstanceAs (Module.Free ℤ (Nonedge S →₀ ℤ))

instance countable : Countable (Lambda S) := Multiplicative.toAdd.injective.countable

variable {S}

def shift (p : Nonedge S) : Lambda S := ofAdd (Finsupp.single p 1)

theorem shift_ne (p : Nonedge S) : shift p ≠ 1 := by
  intro h
  have he := congrArg (fun x : Lambda S => x.toAdd p) h
  exact one_ne_zero (Finsupp.single_eq_same.symm.trans he : (1 : ℤ) = 0)

def incident (x : Vertex) (p : Nonedge S) : Prop :=
  x = .inl p.val.1 ∨ x = .inr p.val.2

def stabilizer (S : Set ℕ) (x : Vertex) : Subgroup (Lambda S) where
  carrier := {g | ∀ p : Nonedge S, ¬incident x p → g.toAdd p = 0}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb p h => by rw [toAdd_mul,add_apply,ha _ h,hb _ h,zero_add]
  inv_mem' := fun ha p h => by rw [toAdd_inv,neg_apply,ha _ h,neg_zero]

theorem shift_mem (p : Nonedge S) {x} (hx : incident x p) : shift p ∈ stabilizer S x := by
  intro q hq
  exact Finsupp.single_eq_of_ne (fun he => hq (he.symm ▸ hx))

theorem stabilizer_eq (S : Set ℕ) (x : Vertex) :
    stabilizer S x = Subgroup.closure (shift '' {p : Nonedge S | incident x p}) := by
  classical
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · intro g
    let H := Subgroup.closure (shift '' {p : Nonedge S | incident x p})
    suffices h : ∀ f : Nonedge S →₀ ℤ, (∀ p, ¬incident x p → f p = 0) → ofAdd f ∈ H from
      h g.toAdd
    intro f
    induction f using Finsupp.induction with
    | zero => intro; exact H.one_mem
    | single_add p n f hp hn ih =>
      intro h
      have hh : incident x p := by
        by_contra he
        have := h p he
        rw [add_apply,Finsupp.single_eq_same,Finsupp.notMem_support_iff.mp hp,add_zero] at this
        exact hn this
      have ht : shift p ∈ H := Subgroup.subset_closure ⟨p,hh,rfl⟩
      rw [ofAdd_add]
      refine H.mul_mem ?_ (ih (fun q hq => ?_))
      · have he : Finsupp.single p n = n • Finsupp.single p (1 : ℤ) := by
          ext i
          simp [Finsupp.single_apply]
        rw [he,ofAdd_zsmul]
        exact zpow_mem ht _
      · have he := h q hq
        rwa [add_apply,Finsupp.single_eq_of_ne (show q ≠ p from
          fun e => hq (e.symm ▸ hh)),zero_add] at he
  · rintro _ ⟨p,hp,rfl⟩
    exact shift_mem _ hp

theorem trivial_inter {i j} (he : edge S i j) {g}
    (hi : g ∈ stabilizer S (.inl i)) (hj : g ∈ stabilizer S (.inr j)) : g = 1 := by
  apply toAdd.injective
  apply Finsupp.ext
  rintro ⟨⟨a,b⟩,hne⟩
  by_cases h : i = a
  · subst a
    exact hj _ (by simp [incident]; intro e; subst b; exact hne he)
  · exact hi _ (by simp [incident,h])

variable (S)

abbrev Left := Σ i : Side, Lambda S ⧸ stabilizer S (.inl i)
abbrev Right := Σ j : Side, Lambda S ⧸ stabilizer S (.inr j)
abbrev Alphabet := Left S ⊕ Right S ⊕ (ℕ × Lambda S)

def move (g : Lambda S) : Alphabet S → Alphabet S
  | .inl p => .inl ⟨p.1, (g : Lambda S ⧸ stabilizer S (.inl p.1))*p.2⟩
  | .inr (.inl p) => .inr (.inl ⟨p.1,(g : Lambda S ⧸ stabilizer S (.inr p.1))*p.2⟩)
  | .inr (.inr p) => .inr (.inr (p.1,g*p.2))

@[instance_reducible] def action : MulAction (Lambda S) (Alphabet S) where
  smul := move S
  one_smul a := by
    change move S 1 a = a
    rcases a with ⟨i,x⟩ | ⟨j,y⟩ | ⟨n,z⟩ <;> simp [move]
  mul_smul g h a := by
    change move S (g*h) a = move S g (move S h a)
    rcases a with ⟨i,x⟩ | ⟨j,y⟩ | ⟨n,z⟩ <;> simp [move, QuotientGroup.mk_mul,mul_assoc]

attribute [local instance] action

def left (i : Side) : Alphabet S := .inl ⟨i,1⟩
def right (j : Side) : Alphabet S := .inr (.inl ⟨j,1⟩)
def old (n : ℕ) : Alphabet S := .inr (.inr (n,1))

theorem left_inj : Function.Injective (left S) :=
  fun _ _ h => congrArg Sigma.fst (Sum.inl.inj h)
theorem right_inj : Function.Injective (right S) :=
  fun _ _ h => congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj h))
theorem old_inj : Function.Injective (old S) :=
  fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1

theorem left_fixed (g : Lambda S) (i : Side) :
    g • left S i = left S i ↔ g ∈ stabilizer S (.inl i) := by
  change move S g _ = _ ↔ _
  simp [move,left,QuotientGroup.eq_one_iff]

theorem right_fixed (g : Lambda S) (i : Side) :
    g • right S i = right S i ↔ g ∈ stabilizer S (.inr i) := by
  change move S g _ = _ ↔ _
  simp [move,right,QuotientGroup.eq_one_iff]

theorem countable_alphabet : Countable (Alphabet S) := inferInstance

end Graph
end
end FreeCenter
