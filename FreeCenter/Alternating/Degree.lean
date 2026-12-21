module

public import FreeCenter.Alternating.Spaces
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The half-codimension χ, additivity and Euclidean division in
`prop:division`(b,c). The convention at zero is immaterial. -/

@[expose] public section

namespace FreeCenter

open Amalgam MulOpposite

universe u v w

noncomputable section

namespace Alternating

variable {E : Type u} {R : Type v} [DivisionRing E] [Ring R] [Nontrivial R]
  (T : Alternating E R)

variable {n m : ℕ} {i : Bool} {x y : R}

open Module

omit [Nontrivial R] in
theorem same_ideal (x : R) (u : Rˣ) :
    let _ := T.scalar
    (T.times (x*u)).range = (T.times x).range := by
  let _ := T.scalar
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact ⟨u*a,(mul_assoc _ _ _).symm⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨(↑u⁻¹ : R)*a, by
      change x * ↑u * _ = x*a
      rw [mul_assoc,Units.mul_inv_cancel_left]⟩

omit [Nontrivial R] in
theorem codim_unit (x : R) (u : Rˣ) : T.codim (x*u) = T.codim x := by
  unfold codim
  rw [T.same_ideal]

theorem finite_codim (hx : x ≠ 0) : T.FiniteCodim x := by
  obtain ⟨n,u,_,h⟩ := T.normalize hx
  have hh := (T.size h).1
  unfold FiniteCodim at *
  rwa [T.same_ideal] at hh

def degree (x : R) := T.codim x / 2

theorem regular_degree (h : T.Regular x n) : T.degree x = n := by
  rw [degree, (T.size h).2]
  omega

omit [Nontrivial R] in
theorem degree_unit (x : R) (u : Rˣ) : T.degree (x*u) = T.degree x := by
  rw [degree,T.codim_unit]; rfl

theorem normalized (hx : x ≠ 0) :
    ∃ u ∈ T.factors, T.Regular (x*u) (T.degree x) := by
  obtain ⟨n,u,hu,h⟩ := T.normalize hx
  exact ⟨u,hu,by rw [← T.degree_unit x u,T.regular_degree h]; exact h⟩

theorem even_codim (hx : x ≠ 0) : T.codim x = 2*T.degree x := by
  obtain ⟨u,_,h⟩ := T.normalized hx
  exact (T.codim_unit x u).symm.trans (T.size h).2

theorem times_inj (hx : x ≠ 0) : Function.Injective (T.times x) := by
  rw [injective_iff_map_eq_zero]
  intro y
  exact T.no_zero hx

include T in
theorem mul_ne (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := fun h => hy (T.no_zero hx h)

/-- The exact sequence with outside terms R/yR and R/xR. -/
theorem codim_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    T.codim (x*y) = T.codim x + T.codim y := by
  let _ := T.scalar
  let X := (T.times x).range
  let Y := (T.times y).range
  let Z := (T.times (x*y)).range
  let p := Z.mapQ X LinearMap.id (by
    rintro _ ⟨a,rfl⟩
    exact ⟨y*a,(mul_assoc _ _ _).symm⟩)
  let j := Y.mapQ Z (T.times x) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨a,mul_assoc _ _ _⟩)
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero Z).mp (show
      Submodule.Quotient.mk (T.times x a) = _ from ha)
    apply (Submodule.Quotient.mk_eq_zero Y).mpr
    exact ⟨b,T.times_inj hx ((mul_assoc x y b).symm.trans hb)⟩
  have hp : Function.Surjective p := by
    intro a
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact ⟨Submodule.Quotient.mk a,rfl⟩
  have hh : p.ker = j.range := by
    ext a
    constructor
    · intro ha
      obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero X).mp
        (show Submodule.Quotient.mk a = _ from LinearMap.mem_ker.mp ha)
      exact ⟨Submodule.Quotient.mk b,congrArg (Submodule.Quotient.mk (p := Z)) hb⟩
    · rintro ⟨b,rfl⟩
      obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ b
      exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero X).mpr ⟨b,rfl⟩)
  have : Module.Finite Eᵐᵒᵖ (R ⧸ Z) := T.finite_codim (T.mul_ne hx hy)
  have he := p.finrank_range_add_finrank_ker
  rw [hh,LinearMap.finrank_range_of_inj hj,LinearMap.range_eq_top.mpr hp,finrank_top] at he
  exact he.symm

theorem degree_mul (hx : x ≠ 0) (hy : y ≠ 0) : T.degree (x*y) = T.degree x + T.degree y := by
  have h := T.codim_mul hx hy
  rw [T.even_codim (T.mul_ne hx hy), T.even_codim hx,T.even_codim hy] at h
  omega

theorem degree_le (hx : x ≠ 0) (h : x ∈ T.layer n) : T.degree x ≤ n := by
  obtain ⟨m,hm,u,_,he⟩ := T.normal_le hx h
  rwa [← T.degree_unit x u,T.regular_degree he]

theorem degree_lt (hx : x ≠ 0) (h : x ∈ T.ending n i) : T.degree x < n := by
  cases n with
  | zero => rw [ending_zero,AddSubgroup.mem_bot] at h; contradiction
  | succ n =>
    obtain ⟨u,_,hu⟩ := T.shorten h
    rw [← T.degree_unit x u]
    exact Nat.lt_succ_of_le (T.degree_le (T.mul_ne hx u.ne_zero) hu)

theorem degree_one : T.degree 1 = 0 := Nat.eq_zero_of_le_zero (T.degree_le one_ne_zero (T.one_layer 0))

theorem unit_iff (hx : x ≠ 0) : IsUnit x ↔ T.degree x = 0 := by
  constructor
  · rintro ⟨u,rfl⟩
    simpa only [one_mul,T.degree_one] using T.degree_unit 1 u
  · intro h
    obtain ⟨u,_,hu⟩ := T.normalized hx
    have hh := hu.1
    rw [h,layer_zero] at hh
    have hh' := (T.P.units false _ (T.P.le false hh) hu.ne).mul (u⁻¹).isUnit
    rwa [Units.mul_inv_cancel_right] at hh'

theorem euclidean (hx : x ≠ 0) (y : R) :
    ∃ q, y - x*q = 0 ∨ T.degree (y - x*q) < T.degree x := by
  obtain ⟨u,_,hu⟩ := T.normalized hx
  obtain ⟨a,ha⟩ := T.reduce hu y false
  rw [mul_assoc] at ha
  exact ⟨u*a, or_iff_not_imp_left.mpr fun h => T.degree_lt h ha⟩

end Alternating
end
end FreeCenter
