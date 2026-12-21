module

public import FreeCenter.Module.Coordinates

/-! The simple module V = B₀ and the action of R in `aux:module`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Quadratic

def mulE := (regular T.A).comp T.f.toRingHom

theorem second_exchange (a : T.E) :
    T.secondOp*T.mulE a = T.mulE (T.σ (T.τ a)) * T.secondOp := by
  apply AddMonoidHom.ext
  intro x
  change T.shift (T.s₀ * (T.f a * x)) = T.f (T.σ (T.τ a)) * T.shift (T.s₀ * x)
  rw [← mul_assoc,T.mul_s₀,mul_assoc,T.shift_mul]

theorem actB_exists : ∃ f : T.B →+* AddMonoid.End T.A,
    (∀ a, f (T.g a) = T.mulE a) ∧ f T.s₁ = T.secondOp :=
  Quadratic.lift (f := T.g.toRingHom) (τ := fun a => T.σ (T.τ a))
    T.sq₁ T.mul_s₁ T.repr₁ T.mulE T.secondOp T.second_square T.second_exchange

def actB := T.actB_exists.choose

def act : T.R →+* AddMonoid.End T.A :=
  Amalgam.lift (f := T.f.toRingHom) (g := T.g.toRingHom) (regular T.A) T.actB
    (fun c => (T.actB_exists.choose_spec.1 c).symm)

instance module : Module T.R T.A := Module.compHom T.A T.act

theorem smul_eq (r : T.R) (x : T.A) : r • x = T.act r x := rfl

theorem smul_A (a x : T.A) : T.i₀ a • x = a*x := by
  have he : T.act (T.i₀ a) = regular T.A a := Amalgam.lift_left ..
  rw [smul_eq,he]
  rfl

theorem smul_E (a : T.E) (x : T.A) : T.i a • x = T.f a*x := T.smul_A _ _

theorem smul_s (x : T.A) : (T.s : T.R) • x = T.s₀*x := T.smul_A _ _

theorem smul_s' (x : T.A) : (T.s' : T.R) • x = T.shift (T.s₀*x) := by
  have he : T.act (T.i₁ T.s₁) = T.actB T.s₁ := Amalgam.lift_right ..
  rw [smul_eq,show (T.s' : T.R) = T.i₁ T.s₁ from rfl,he,
    show T.actB _ = _ from T.actB_exists.choose_spec.2]
  rfl

theorem smul_t (x : T.A) : (T.t : T.R) • x = T.shift x := by
  have he := T.smul_s' ((↑T.s₀⁻¹ : T.A)*x)
  rw [← T.ts,Units.val_mul,mul_smul,T.smul_s,Units.mul_inv_cancel_left] at he
  exact he

theorem smul_coords (a b) :
    (T.t : T.R) • (T.f a + T.f b*T.s₀) = T.f (T.σ a) + T.f (T.σ b)*T.s₀ := by
  rw [T.smul_t]
  exact T.shift_apply _ _

theorem t_one : (T.t : T.R) • (1 : T.A) = 1 := (T.smul_t _).trans T.shift_one

theorem minus_one : ((T.t : T.R)-1) • (1 : T.A) = 0 := by
  rw [sub_smul,t_one,one_smul,sub_self]

theorem R_induct {C : T.R → Prop} (ha : ∀ a, C (T.i₀ a)) (ht : C T.t)
    (hadd : ∀ x y, C x → C y → C (x+y)) (hmul : ∀ x y, C x → C y → C (x*y)) (x) : C x := by
  have hb (a : T.B) : C (T.i₁ a) := by
    obtain ⟨⟨b,c⟩,rfl,_⟩ := T.repr₁ a
    change C (T.i₁ (T.g b + T.g c * T.s₁))
    rw [map_add,map_mul,T.i_right,T.i_right, show T.i₁ T.s₁ = (T.s' : T.R) from rfl,
      ← T.ts,Units.val_mul]
    exact hadd _ _ (ha _) (hmul _ _ (ha _) (hmul _ _ ht (ha _)))
  exact Amalgam.induction T.f.toRingHom T.g.toRingHom ha hb hmul hadd x

end Twins
end
end FreeCenter
