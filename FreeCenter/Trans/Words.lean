module

public import FreeCenter.Trans.Coordinates

/-! The spanning words of `prop:trans`, oriented for the left
endpoint of the interval. Use t⁻¹s and s⁻¹ in alternation. They
are respectively a conjugate of ts and the inverse of s. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open FreeCenter.Trans

variable {n : ℕ}

def rho (j : ℕ) := if j % 2 = 0 then T.t⁻¹*T.s else T.s⁻¹
def omegaWord (j : ℕ) := prefixProd T.rho j

theorem rho_even (i) : T.rho (2*i) = T.t⁻¹*T.s := by simp [rho]
theorem rho_odd (i) : T.rho (2*i+1) = T.s⁻¹ := by simp [rho]
theorem rho_conj : T.t⁻¹*T.s = MulAut.conj T.s T.s' := by
  rw [← T.ts,map_mul,T.reflect_t,MulAut.conj_apply,mul_inv_cancel_right]

@[simp] theorem omega_zero : T.omegaWord 0 = 1 := rfl
theorem omega_succ (j : ℕ) : T.omegaWord (j+1) = T.omegaWord j*T.rho j := rfl

theorem omega_even (i : ℕ) : T.omegaWord (2*i) = T.t ^ (-(i : ℤ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega,omega_succ,omega_succ,rho_even,rho_odd,ih,
      mul_assoc, mul_inv_cancel_right,Nat.cast_succ,neg_add,zpow_add,zpow_neg_one]

theorem omega_odd (i : ℕ) : T.omegaWord (2*i+1) = T.t ^ (-(i : ℤ)-1)*T.s := by
  rw [omega_succ,rho_even,omega_even,← mul_assoc,zpow_sub_one]

theorem move_t (n : ℤ) (x : T.E) : ((T.t^n : T.Rˣ) : T.R)*T.i x =
    T.i ((T.σ ^ n) x)*((T.t^n : T.Rˣ) : T.R) := by
  have he : T.ofR (↑(T.t^n)) = (↑(T.tD^n) : T.D) :=
    congrArg Units.val (map_zpow T.inR T.t n)
  apply T.full.injective
  rw [map_mul,map_mul,he]
  exact (ad_eq_iff ..).mp (T.ad_pow n x)

/-- Laurent spanning in the actual ring used by the module. -/
@[elab_as_elim]
theorem laurent_induction {P : T.R → Prop} (r : T.R)
    (monomial : ∀ a : T.E, ∀ n : ℤ, P (T.i a*↑(T.t^n)) ∧ P (T.i a*↑(T.t^n)*↑T.s))
    (sum : ∀ x y, P x → P y → P (x+y)) : P r := by
  have he (f : T.Laurent) : ∃ z, T.ofR z = T.poly f ∧ P z ∧ P (z*↑T.s) := by
    induction f using SkewMonoidAlgebra.induction_on' with
    | single i a =>
      refine ⟨_,?_,monomial a i.toAdd⟩
      change T.ofR _ = T.poly (SkewMonoidAlgebra.single (Multiplicative.ofAdd i.toAdd) a)
      rw [map_mul,poly_single]
      exact congrArg (T.inE a * ·) ((congrArg Units.val (map_zpow T.inR T.t i.toAdd)).trans
        (Units.val_zpow_eq_zpow_val ..))
    | add f g hf hg =>
      obtain ⟨x,hx,ha,hb⟩ := hf
      obtain ⟨y,hy,hc,hd⟩ := hg
      exact ⟨x+y,by rw [map_add,map_add,hx,hy],sum _ _ ha hc,by rw [add_mul]; exact sum _ _ hb hd⟩
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,hr⟩ := T.poly_span r
  obtain ⟨x,hx,h₁,_⟩ := he a
  obtain ⟨y,hy,_,h₂⟩ := he b
  have eq : x+y*(T.s : T.R) = r := T.full.injective (by rw [map_add,map_mul,hx,hy]; exact hr)
  exact eq ▸ sum _ _ h₁ h₂

/-- Sufficiently negative translates of either monomial land among
nonempty prefixes. -/
theorem tails (n : ℤ) (hn : n < 0) :
    (∃ i : ℕ, T.omegaWord (i+1) = T.t^n) ∧
    ∃ i : ℕ, T.omegaWord (i+1) = T.t^n*T.s := by
  let i := (-n-1).toNat
  have hi : n = -(i : ℤ)-1 := by unfold i; omega
  constructor
  · exact ⟨2*i+1,by rw [show 2*i+1+1 = 2*(i+1) by omega,omega_even,show -(↑(i+1) : ℤ) = n by omega]⟩
  exact ⟨2*i,by rw [omega_odd,← hi]⟩

end Twins
end
end FreeCenter
