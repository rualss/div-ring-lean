module

public import FreeCenter.Alternating.Divide
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Projection

/-! The finite-dimensional filtration on the right, and the 2m
coordinates of a remainder, `prop:division`(b). -/

@[expose] public section

namespace FreeCenter

open Amalgam MulOpposite

universe u v w

noncomputable section


open Module

section General

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

theorem rank_step (X Y : Submodule K V) (h : X ≤ Y) (v : V) (hv : v ∈ Y)
    (hi : ∀ a : K, a • v ∈ X → a = 0)
    (hs : ∀ x ∈ Y, ∃ a : K, x - a • v ∈ X) {n : ℕ}
    (hx : Module.Finite K X ∧ finrank K X = n) :
    Module.Finite K Y ∧ finrank K Y = n+1 := by
  let f : X × K →ₗ[K] Y :=
    { toFun := fun p => ⟨p.1.val + p.2 • v, add_mem (h p.1.prop) (Y.smul_mem _ hv)⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_smul]
        exact add_add_add_comm ..
      map_smul' := by
        intro a p
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, smul_add, smul_assoc,
          RingHom.id_apply] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x,a⟩ ha
    have hh : x.val + a • v = 0 := congrArg Subtype.val ha
    obtain rfl : a = 0 := hi a (by rw [eq_neg_of_add_eq_zero_right hh]; exact neg_mem x.prop)
    rw [zero_smul,add_zero] at hh
    exact Prod.ext (Subtype.ext hh) rfl
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨a,ha⟩ := hs _ x.prop
    exact ⟨(⟨_,ha⟩,a),Subtype.ext (sub_add_cancel _ _)⟩
  let _ := hx.1
  let e := LinearEquiv.ofBijective f ⟨hinj,hsurj⟩
  exact ⟨Module.Finite.of_surjective f hsurj, e.finrank_eq.symm.trans (by
    rw [Module.finrank_prod,hx.2,Module.finrank_self])⟩

end General

namespace Alternating

variable {E : Type u} {R : Type v} [DivisionRing E] [Ring R] [Nontrivial R]
  (T : Alternating E R)

@[instance_reducible] def scalar : Module Eᵐᵒᵖ R := Module.compHom R T.base.op

def level (n : ℕ) : let _ := T.scalar; Submodule Eᵐᵒᵖ R :=
  let _ := T.scalar
  { T.layer n with smul_mem' := fun a _ h => T.scale h a.unop }

def half (n : ℕ) (i : Bool) : let _ := T.scalar; Submodule Eᵐᵒᵖ R :=
  let _ := T.scalar
  { T.ending n i with smul_mem' := fun a _ h => T.preserve h (T.base_mem _ a.unop) }

theorem rank_half (n : ℕ) (i : Bool) :
    let _ := T.scalar
    Module.Finite Eᵐᵒᵖ (T.half n i) ∧ finrank Eᵐᵒᵖ (T.half n i) = 2*n := by
  let _ := T.scalar
  induction n generalizing i with
  | zero =>
    rw [show T.half 0 i = ⊥ from SetLike.ext fun x => by
      change x ∈ T.ending 0 i ↔ x = 0
      rw [ending_zero,AddSubgroup.mem_bot]]
    simp
    infer_instance
  | succ n ih =>
    have h₁ : Module.Finite Eᵐᵒᵖ (T.level n) ∧ finrank Eᵐᵒᵖ (T.level n) = 2*n+1 := by
      apply rank_step (T.half n (!i)) _ (T.le_layer n (!i)) (T.word n i) (T.word_height _ _).1
        _ _ (ih _)
      · exact fun a h => unop_injective (T.coeff_zero (a := a.unop) h)
      · intro x hx
        obtain ⟨a,ha⟩ := T.peel _ i x hx
        exact ⟨op a,ha⟩
    rw [Nat.mul_succ]
    apply rank_step (T.level n) _ (T.le_ending n i) (T.word (n+1) i) (T.word_end _ _)
      _ _ h₁
    · exact fun a h => unop_injective (T.coeff_zero (a := a.unop) (T.le_ending n (!i) h))
    · intro x hx
      obtain ⟨a,ha⟩ := T.peel_last (i := i) hx
      exact ⟨op a,ha⟩

def times (x : R) : let _ := T.scalar; R →ₗ[Eᵐᵒᵖ] R :=
  let _ := T.scalar
  { toFun := fun y => x * y
    map_add' := mul_add _
    map_smul' := fun a y => (mul_assoc x y (T.base a.unop)).symm }

/-- Dimension of R/xR over the opposite division ring. -/
def codim (x : R) : ℕ :=
  let _ := T.scalar
  finrank Eᵐᵒᵖ (R ⧸ (T.times x).range)

def FiniteCodim (x : R) : Prop :=
  let _ := T.scalar
  Module.Finite Eᵐᵒᵖ (R ⧸ (T.times x).range)

theorem compl {n : ℕ} {x : R} (h : T.Regular x n) (i : Bool) :
    let _ := T.scalar
    IsCompl (T.times x).range (T.half n i) := by
  let _ := T.scalar
  constructor
  · rw [disjoint_iff]
    apply le_antisymm _ bot_le
    rintro _ ⟨⟨a,rfl⟩,ha⟩
    rw [T.disjoint (i := i) h (y := a) ha, map_zero]
    exact zero_mem _
  · rw [codisjoint_iff]
    apply top_unique
    intro y _
    obtain ⟨a,ha⟩ := T.reduce h y i
    exact Submodule.mem_sup.mpr ⟨x*a,⟨a,rfl⟩,_,ha,add_sub_cancel _ _⟩

theorem size {n : ℕ} {x : R} (h : T.Regular x n) :
    T.FiniteCodim x ∧ T.codim x = 2*n := by
  let _ := T.scalar
  obtain ⟨hh,he⟩ := T.rank_half n false
  let e := Submodule.quotientEquivOfIsCompl _ _ (T.compl h false)
  exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    e.finrank_eq.trans he⟩

end Alternating
end
end FreeCenter
