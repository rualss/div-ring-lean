module

public import FreeCenter.Trans.Span

/-! Unit factors and the prefix identity in Step 3 of `prop:trans`.
The two types of factors lie in conjugates of the quadratic pieces. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open FreeCenter.Trans

variable {n : ℕ}

theorem exchange_s_inv (a : T.E) :
    (↑T.s⁻¹ : T.R) * T.i a = T.i (T.τ.symm a) * ↑T.s⁻¹ := by
  apply (Units.mul_right_inj T.s).mp
  rw [Units.mul_inv_cancel_left,← mul_assoc,T.exchange_s,AlgEquiv.apply_symm_apply,Units.mul_inv_cancel_right]

theorem exchange_rho_even (a : T.E) :
    (↑(T.t⁻¹*T.s) : T.R) * T.i a = T.i (T.σ.symm (T.τ a)) * ↑(T.t⁻¹*T.s) := by
  rw [Units.val_mul,mul_assoc,T.exchange_s,← mul_assoc]
  have h := T.move_t (-1) (T.τ a)
  rw [zpow_neg_one,zpow_neg_one] at h
  rw [h,mul_assoc]
  rfl

theorem unit_second (a : T.E) : IsUnit (1 + T.i a * (T.s' : T.R)) := by
  have hn : (1 : T.B) + T.g a * T.s₁ ≠ 0 := by
    intro he
    have hu := (T.repr₁ 0).unique (y₁ := (1,a)) (y₂ := (0,0))
      (by simpa using he) (by simp)
    exact one_ne_zero (congrArg Prod.fst hu)
  have := (isUnit_iff_ne_zero.mpr hn).map T.i₁
  rw [map_add,map_one,map_mul,i_right] at this
  exact this

theorem unit_first (a : T.E) : IsUnit (1 + T.i a * (↑T.s⁻¹ : T.R)) := by
  have hn : (T.s₀ : T.A) + T.f a ≠ 0 := by
    intro he
    have hu := (T.repr₀ 0).unique (y₁ := (a,1)) (y₂ := (0,0))
      (by simpa [add_comm] using he) (by simp)
    exact one_ne_zero (congrArg Prod.snd hu)
  have h : IsUnit ((T.s : T.R) + T.i a) := by
    have := (isUnit_iff_ne_zero.mpr hn).map T.i₀
    rw [map_add] at this
    exact this
  simpa only [add_mul,Units.mul_inv] using h.mul T.s⁻¹.isUnit

theorem unit_rho (a : T.E) (j : ℕ) : IsUnit (1 + T.i a * (T.rho j : T.R)) := by
  rw [rho]
  split
  · have h := (T.s.isUnit.mul (T.unit_second (T.τ.symm a))).mul T.s⁻¹.isUnit
    rw [mul_add,mul_one,add_mul,Units.mul_inv,← mul_assoc,T.exchange_s,
      AlgEquiv.apply_symm_apply,mul_assoc,mul_assoc,← Units.val_mul,← Units.val_mul] at h
    rw [T.rho_conj,MulAut.conj_apply,mul_assoc]
    exact h
  exact T.unit_first _

def part (a : ℕ → T.E) (j : ℕ) := 1 + T.i (a j) * (T.rho j : T.R)

def factors (a : ℕ → T.E) (s : List ℕ) : T.R := (s.map (T.part a)).prod
def subword (s : List ℕ) : T.Rˣ := (s.map T.rho).prod

theorem factors_unit (a : ℕ → T.E) (s : List ℕ) : IsUnit (T.factors a s) := by
  induction s with
  | nil => exact isUnit_one
  | cons j l ih => exact (T.unit_rho (a j) j).mul ih

theorem subword_append (l r : List ℕ) : T.subword (l++r) = T.subword l * T.subword r := by
  simp [subword]

theorem subword_extend (l : List ℕ) (j) : T.subword (l ++ [j]) = T.subword l * T.rho j := by
  rw [subword_append,subword,subword]; simp

theorem subword_range (j) : T.subword (List.range j) = T.omegaWord j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.range_succ,subword_extend,ih,omega_succ]

theorem develop (a : ℕ → T.E) (l : List ℕ) (j : ℕ) (x : T.E)
    (hx : (T.subword l : T.R)*T.i (a j) = T.i x*(T.subword l : T.R)) (s : List ℕ) :
    (T.subword l : T.R)*T.factors a (j::s) =
      (T.subword l : T.R)*T.factors a s + T.i x*((T.subword (l++[j]) : T.R)*T.factors a s) := by
  change _ * (T.part a j * T.factors a s) = _
  rw [part,← mul_assoc,mul_add,mul_one,← mul_assoc _ (T.i (a j)),hx,add_mul,
    subword_extend,Units.val_mul,mul_assoc (T.i x),mul_assoc (T.i x)]

end Twins
end
end FreeCenter
