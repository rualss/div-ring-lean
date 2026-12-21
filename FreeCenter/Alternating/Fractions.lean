module

public import FreeCenter.Alternating.Both
public import FreeCenter.OreField
public import FreeCenter.Degrees

/-! The two Ore conditions and the degree character on fractions
in `prop:division`, lines 834–837. -/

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

theorem infinite_rank :
    let _ := T.scalar
    ¬ Module.Finite Eᵐᵒᵖ R := by
  let _ := T.scalar
  change ¬ Module.Finite Eᵐᵒᵖ R
  intro h
  let n := finrank Eᵐᵒᵖ R
  have he := (T.half (n+1) false).finrank_le
  rw [(T.rank_half _ _).2] at he
  unfold n at he
  omega

include T in
theorem common_right (x y : R) (hy : y ≠ 0) : ∃ a b : R, a ≠ 0 ∧ x*a = y*b := by
  let _ := T.scalar
  let Y := (T.times y).range
  let f := Y.mkQ.comp (T.times x)
  have hc : Module.Finite Eᵐᵒᵖ (R ⧸ Y) := T.finite_codim hy
  have hh : ¬ Function.Injective f := fun h =>
    T.infinite_rank (Module.Finite.of_injective f h)
  rw [injective_iff_map_eq_zero] at hh
  push Not at hh
  obtain ⟨a,ha,ha'⟩ := hh
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero Y).mp ha
  exact ⟨a,b,ha',hb.symm⟩

include T in
theorem common_left (x y : R) (hy : y ≠ 0) : ∃ a b : R, a ≠ 0 ∧ a*x = b*y := by
  obtain ⟨a,b,ha,hb⟩ := T.dual.common_right (op x) (op y) ((op_ne_zero_iff _).mpr hy)
  exact ⟨a.unop,b.unop,fun h => ha (congrArg op h),congrArg unop hb⟩

include T in
theorem domain : NoZeroDivisors R :=
  ⟨fun h => or_iff_not_imp_left.mpr fun hn => T.no_zero hn h⟩

@[instance_reducible] def oreSet [NoZeroDivisors R] (T : Alternating E R) :
    OreLocalization.OreSet (nonZeroDivisors R) := Classical.choice (by
  apply OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr
  intro r s
  obtain ⟨u,v,hu,he⟩ := T.common_left r s (nonZeroDivisors.coe_ne_zero s)
  exact ⟨v,⟨u,mem_nonZeroDivisors_of_ne_zero hu⟩,he⟩)

variable {D : Type*} [DivisionRing D] {j : R →+* D} (h : LeftFractions j)

include T in
theorem fractions (hj : FullFraction j) : LeftFractions j := by
  have := T.domain
  let _ := T.oreSet
  exact Ore.of_generated hj.injective hj.generates

include T h in
theorem right_fractions (d : D) : ∃ a b : R, a ≠ 0 ∧ d * j a = j b := by
  obtain ⟨x,y,hx,he⟩ := h.represents d
  obtain ⟨a,b,ha,hb⟩ := T.common_right y x hx
  refine ⟨a,b,ha,mul_left_cancel₀ ((map_ne_zero_iff _ h.injective).mpr hx) ?_⟩
  rw [← mul_assoc,he,← map_mul,hb,map_mul]

omit [Nontrivial R] in
include h in
theorem numerator_ne {d : Dˣ} (hx : x ≠ 0) (he : j x * d = j y) : y ≠ 0 := by
  intro hy
  exact mul_ne_zero ((map_ne_zero_iff j h.injective).mpr hx) d.ne_zero
    (he.trans (hy ▸ map_zero _))

def value (T : Alternating E R) (h : LeftFractions j) (d : Dˣ) : ℤ :=
  let p := h.represents d
  (T.degree p.choose_spec.choose : ℤ) - T.degree p.choose

theorem value_eq {d : Dˣ} (hx : x ≠ 0) (he : j x * d = j y) :
    T.value h d = (T.degree y : ℤ) - T.degree x := by
  let a := (h.represents d).choose
  let b := (h.represents d).choose_spec.choose
  obtain ⟨ha,hb⟩ := (h.represents d).choose_spec.choose_spec
  change a ≠ 0 at ha
  change j a * d = j b at hb
  obtain ⟨r,s,hr,hrs⟩ := T.common_left x a ha
  have hs : s ≠ 0 := fun h' => T.mul_ne hr hx (hrs.trans (by rw [h',zero_mul]))
  have hby : r*y = s*b := h.injective (by
    rw [map_mul,map_mul,← he,← hb,← mul_assoc,← mul_assoc,← map_mul,← map_mul,hrs])
  have e := congrArg T.degree hby
  have e' := congrArg T.degree hrs
  rw [T.degree_mul hr (numerator_ne h hx he),T.degree_mul hs (numerator_ne h ha hb)] at e
  rw [T.degree_mul hr hx,T.degree_mul hs ha] at e'
  change (T.degree b : ℤ) - _ = _
  change (T.degree b : ℤ) - T.degree a = _
  omega

theorem value_mul (d e : Dˣ) : T.value h (d*e) = T.value h d + T.value h e := by
  obtain ⟨a,b,ha,hb⟩ := h.represents d
  obtain ⟨c,t,hc,ht⟩ := h.represents e
  have hb' := numerator_ne (d := d) h ha hb
  have ht' := numerator_ne (d := e) h hc ht
  obtain ⟨r,s,hr,hrs⟩ := T.common_left b c hc
  have hs : s ≠ 0 := fun h' => T.mul_ne hr hb' (hrs.trans (by rw [h',zero_mul]))
  have he : j (r*a) * ((↑(d*e)) : D) = j (s*t) := by
    rw [map_mul,Units.val_mul,mul_assoc,← mul_assoc (j a),hb,← mul_assoc,← map_mul,
      hrs,map_mul,mul_assoc,ht,map_mul]
  have hdeg := congrArg T.degree hrs
  rw [T.degree_mul hr hb',T.degree_mul hs hc] at hdeg
  rw [T.value_eq h (T.mul_ne hr ha) he,T.value_eq (d := d) h ha hb,T.value_eq (d := e) h hc ht,
    T.degree_mul hs ht',T.degree_mul hr ha]
  omega

/-- The extension is a group homomorphism on the entire unit group. -/
def character (T : Alternating E R) (h : LeftFractions j) : Dˣ →* Multiplicative ℤ where
  toFun d := Multiplicative.ofAdd (T.value h d)
  map_one' := by
    have hh := T.value_mul h 1 1
    rw [one_mul] at hh
    exact congrArg Multiplicative.ofAdd (show T.value h 1 = 0 by omega)
  map_mul' d e := congrArg Multiplicative.ofAdd (T.value_mul h d e)

theorem character_apply {d : Dˣ} (hd : (d : D) = j x) :
    FreeCenter.degree (T.character h) d = T.degree x := by
  have he : j 1 * d = j x := by rw [map_one,one_mul,hd]
  exact (T.value_eq h one_ne_zero he).trans (by rw [T.degree_one,Nat.cast_zero,sub_zero])

theorem character_right {d : Dˣ} (hy : y ≠ 0) (he : (d : D) * j y = j x) :
    FreeCenter.degree (T.character h) d = (T.degree x : ℤ) - T.degree y := by
  let u := Units.mk0 _ ((map_ne_zero_iff _ h.injective).mpr hy)
  have hh := T.character_apply (d := d*u) h he
  rw [FreeCenter.degree_mul,T.character_apply (x := y) h (d := u) rfl] at hh
  omega

end Alternating
end
end FreeCenter
