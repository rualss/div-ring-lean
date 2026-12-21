module

public import FreeCenter.Amalgam.NormalForm

/-! The right normal form in `base:cohn` via the opposite coproduct. -/

@[expose] public section

namespace FreeCenter.Amalgam

open MulOpposite

variable {K A B : Type*} [DivisionRing K] [DivisionRing A] [DivisionRing B]
  (f : K →+* A) (g : K →+* B)

/-- Move the opposite across a ring homomorphism. -/
def reverseHom {R S : Type*} [Ring R] [Ring S] (h : Rᵐᵒᵖ →+* S) : R →+* Sᵐᵒᵖ where
  toFun x := op (h (op x))
  map_zero' := by rw [op_zero, map_zero, op_zero]
  map_one' := by rw [op_one, map_one, op_one]
  map_add' x y := by rw [op_add, map_add, op_add]
  map_mul' x y := by rw [op_mul, map_mul, op_mul]

def toOpp : Product f g →+* (Product f.op g.op)ᵐᵒᵖ :=
  lift (reverseHom (left f.op g.op)) (reverseHom (rightMap f.op g.op))
    (fun c => congrArg op (identify f.op g.op (op c)))

def fromOpp : Product f.op g.op →+* (Product f g)ᵐᵒᵖ :=
  lift (left f g).op (rightMap f g).op
    (fun c => congrArg op (identify f g c.unop))

theorem toOpp_left (a : A) : toOpp f g (left f g a) = op (left f.op g.op (op a)) := lift_left ..
theorem toOpp_right (b : B) : toOpp f g (rightMap f g b) = op (rightMap f.op g.op (op b)) :=
  lift_right ..
theorem fromOpp_left (a : Aᵐᵒᵖ) : fromOpp f g (left f.op g.op a) = op (left f g a.unop) :=
  lift_left ..
theorem fromOpp_right (b : Bᵐᵒᵖ) :
    fromOpp f g (rightMap f.op g.op b) = op (rightMap f g b.unop) := lift_right ..

/-- Reversing the words gives an anti-isomorphism, with explicit
behavior on both factors. -/
def opposite : Product f g ≃+* (Product f.op g.op)ᵐᵒᵖ where
  toFun := toOpp f g
  invFun z := (fromOpp f g z.unop).unop
  map_mul' := map_mul _
  map_add' := map_add _
  left_inv x := by
    dsimp only
    induction x using induction f g with
    | l a => rw [toOpp_left, unop_op, fromOpp_left, unop_op, unop_op]
    | r b => rw [toOpp_right, unop_op, fromOpp_right, unop_op, unop_op]
    | add x y hx hy => rw [map_add, unop_add, map_add, unop_add, hx, hy]
    | mul x y hx hy => rw [map_mul, unop_mul, map_mul, unop_mul, hx, hy]
  right_inv z := by
    dsimp only
    obtain ⟨x, rfl⟩ := op_surjective z
    rw [unop_op]
    induction x using induction f.op g.op with
    | l a => rw [fromOpp_left, unop_op, toOpp_left, op_unop]
    | r b => rw [fromOpp_right, unop_op, toOpp_right, op_unop]
    | add x y hx hy => rw [map_add, unop_add, map_add, hx, hy, op_add]
    | mul x y hx hy => rw [map_mul, unop_mul, map_mul, hx, hy, op_mul]

/-- Every length bound large enough gives unique right coefficients.
Use `Pair.combo_single` in the opposite ring: a left coefficient there
is a right coefficient here, and word multiplication is reversed. -/
theorem right_normal_form :
    ∃ b : ∀ i, (pair f.op g.op).FactorBasis i, ∀ x : Product f g, ∃ d : ℕ, ∀ n ≥ d,
      ∃! c : Pair.Coordinates b n, (opposite f g).symm (op (Pair.expand b n c ())) = x := by
  obtain ⟨b, hb⟩ := (pair f.op g.op).has_normal_form
  refine ⟨b, fun x => ?_⟩
  obtain ⟨d, hd⟩ := hb ((opposite f g) x).unop
  refine ⟨d, fun n hn => ?_⟩
  obtain ⟨c, hc, hu⟩ := hd n hn
  refine ⟨c, by dsimp only; rw [hc, op_unop, RingEquiv.symm_apply_apply], fun c' hc' => ?_⟩
  apply hu
  rw [← hc', RingEquiv.apply_symm_apply, unop_op]

end FreeCenter.Amalgam
