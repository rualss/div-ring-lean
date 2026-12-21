module

public import FreeCenter.Stable.LeftCodimension
public import Mathlib.Algebra.Ring.Periodic

/-! Reduction of both families of monomials modulo the principal
left ideal R(t^q−1), in `thm:ring`(b), lines 1434–1435. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


namespace PowerClasses

variable (q : ℕ)

local notation "f" => (T.t : T.R)^q - 1
local notation "U" => Ideal.span ({f} : Set T.R)
local notation "V" => T.R ⧸ U


def word (j : ℤ) (b : Bool) : T.Rˣ := T.t^j * (if b then T.s else 1)

def value (b : Bool) (j : ℤ) : V := (U).mkQ (word T j b)

theorem shift_class (x : T.Rˣ) : (U).mkQ (↑(x * T.t^q)) = (U).mkQ x := by
  apply (Submodule.Quotient.eq _).mpr
  rw [Units.val_mul,Units.val_pow_eq_pow_val,← mul_sub_one]
  exact Ideal.mem_span_singleton'.mpr ⟨_,rfl⟩

theorem flip (q : ℕ) : T.s * T.t^q = (T.t^q)⁻¹ * T.s := by
  have he := map_pow (MulAut.conj T.s) T.t q
  rw [T.reflect_t,inv_pow,MulAut.conj_apply] at he
  exact mul_inv_eq_iff_eq_mul.mp he

theorem periodic (b : Bool) : Function.Periodic (value T q b) (q : ℤ) := by
  intro j
  cases b
  · simpa only [value,word,Bool.false_eq_true,ite_false,mul_one,zpow_add,zpow_natCast] using
      shift_class T q (T.t^j)
  have he : T.t^(j+q) * T.s * T.t^q = T.t^j*T.s := by
    rw [mul_assoc,flip,zpow_add,zpow_natCast,← mul_assoc,mul_inv_cancel_right]
  have hh := shift_class T q (T.t^(j+q) * T.s)
  rw [he] at hh
  exact hh.symm

def family (i : Fin q × Bool) : V := value T q i.2 i.1.val

theorem residue (hq : 0 < q) (b : Bool) (j : ℤ) : value T q b j ∈ Set.range (family T q) := by
  have hl := Int.emod_nonneg j (show (q : ℤ) ≠ 0 by omega)
  have hu := Int.emod_lt_of_pos j (show (0:ℤ) < q by omega)
  let r : Fin q := ⟨(j%q).toNat,by omega⟩
  have he := (periodic T q b).int_mul (j/q) (j%q)
  rw [Int.cast_id,mul_comm (j/↑q),Int.emod_add_mul_ediv] at he
  refine ⟨(r,b),?_⟩
  change value T q b r.val = _
  rw [show (r.val : ℤ) = j%q by dsimp [r];omega,he]

end PowerClasses
end Twins
end
end FreeCenter
