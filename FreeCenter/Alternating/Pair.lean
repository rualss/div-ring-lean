module

public import FreeCenter.Amalgam.Opposite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Ring.Subring.MulOpposite

/-! Quadratic factors with specified normalizing letters, for the two
sides of `lem:amalgam` and `prop:division`. -/

@[expose] public section

namespace FreeCenter

open Amalgam MulOpposite

universe u v w

noncomputable section


/-- A coproduct of two quadratic division rings with one common
coefficient ring. Neither action need be central. -/
structure Alternating (E : Type u) (R : Type v) [DivisionRing E] [Ring R] where
  P : Amalgam.Pair R
  base : E →+* R
  range : P.K = base.range
  s : Bool → R
  mem : ∀ i, s i ∈ P.side i
  outside : ∀ i, s i ∉ P.K
  φ : Bool → E ≃+* E
  exchange : ∀ i a, s i * base a = base (φ i a) * s i
  split : ∀ i a, a ∈ P.side i → ∃ b c, a = base b + base c * s i
  inverse : ∀ i a, a ∈ P.side i → a ≠ 0 → ∃ b ∈ P.side i, a*b = 1 ∧ b*a = 1

namespace Alternating

variable {E : Type u} {R : Type v} [DivisionRing E] [Ring R] [Nontrivial R]
  (T : Alternating E R)

omit [Nontrivial R] in
theorem in_base (a : E) : T.base a ∈ T.P.K := by rw [T.range]; exact T.base.mem_range_self _

omit [Nontrivial R] in
theorem base_mem (j) (a : E) : T.base a ∈ T.P.side j := T.P.le j (T.in_base a)

omit [Nontrivial R] in
theorem as_base {a : R} (ha : a ∈ T.P.K) : ∃ t, T.base t = a := by
  rw [T.range] at ha
  exact RingHom.mem_range.mp ha

omit [Nontrivial R] in
theorem move (j) (a : E) : T.base a * T.s j = T.s j * T.base ((T.φ j).symm a) := by
  rw [T.exchange,RingEquiv.apply_symm_apply]

omit [Nontrivial R] in
theorem split_right (j) {x : R} (hx : x ∈ T.P.side j) : ∃ a b, x = T.base a + T.s j * T.base b := by
  obtain ⟨a,b,h⟩ := T.split _ _ hx
  exact ⟨a,_,h.trans (congrArg (T.base a + ·) (T.move j b))⟩

omit [Nontrivial R] in
theorem op_range : T.P.K.op = T.base.op.range := by
  ext x
  rw [Subring.mem_op,T.range,RingHom.mem_range,RingHom.mem_range]
  exact ⟨fun ⟨a,h⟩ => ⟨op a,congrArg op h⟩,fun ⟨a,h⟩ => ⟨a.unop,congrArg unop h⟩⟩

/-- The opposite enjoys the same free-product property. -/
def reverse : Amalgam.Pair Rᵐᵒᵖ where
  K := T.P.K.op
  side i := (T.P.side i).op
  div := by rw [T.op_range]; exact Amalgam.range_div _
  le i := fun _ h => T.P.le i h
  units i a ha hn := (T.P.units i a.unop ha (fun h => hn (congrArg op h))).op
  gen := by
    have he := congrArg Subring.op T.P.gen
    rw [Subring.op_top,Subring.op_closure] at he
    exact he
  glue := by
    intro i Q _ f g h
    obtain ⟨a,ha,hb⟩ := T.P.glue i (Amalgam.reverseHom f) (Amalgam.reverseHom g)
      (fun x hx => congrArg op (h (op x) hx))
    let l : Rᵐᵒᵖ →+* Q :=
      { toFun := fun x => (a x.unop).unop
        map_zero' := by simp
        map_one' := by simp
        map_add' := by intros; simp
        map_mul' := by intros; simp }
    exact ⟨l,fun x hx => congrArg unop (ha x.unop hx),fun x hx => congrArg unop (hb x.unop hx)⟩

/-- Reverse all products, inverting each coefficient automorphism. -/
def dual : Alternating Eᵐᵒᵖ Rᵐᵒᵖ where
  P := T.reverse
  base := T.base.op
  range := T.op_range
  s i := op (T.s i)
  mem i := T.mem i
  outside i := T.outside i
  φ i := RingEquiv.op (T.φ i).symm
  exchange i a := congrArg op (T.move i a.unop)
  split i a ha := by
    obtain ⟨x,y,h⟩ := T.split_right i (x := a.unop) ha
    exact ⟨op x, op y,congrArg op h⟩
  inverse i a ha hn := by
    obtain ⟨b,hb,h,k⟩ := T.inverse i a.unop ha (fun h => hn (congrArg op h))
    exact ⟨op b,hb,congrArg op k,congrArg op h⟩

theorem base_ne {a : E} (h : a ≠ 0) : T.base a ≠ 0 :=
  (map_ne_zero_iff T.base T.base.injective).mpr h

omit [Nontrivial R] in
theorem s_ne (j) : T.s j ≠ 0 := fun h => T.outside j (h ▸ zero_mem _)

omit [Nontrivial R] in
theorem s_unit (j) : IsUnit (T.s j) := T.P.units j _ (T.mem _) (T.s_ne _)

end Alternating
end
end FreeCenter
