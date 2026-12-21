module

public import FreeCenter.Module.Action

/-! The fixed ring Δ acts on the right, and its opposite is the
endomorphism ring of V, `aux:module` and `prop:module`(c). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


def fixedField : Subfield T.E where
  carrier := {x | T.σ x = x}
  zero_mem' := map_zero _
  one_mem' := map_one _
  add_mem' := fun {_ _} hx hy => (map_add T.σ _ _).trans (congrArg₂ (· + ·) hx hy)
  mul_mem' := fun {_ _} hx hy => (map_mul T.σ _ _).trans (congrArg₂ (· * ·) hx hy)
  neg_mem' := fun {_} hx => (map_neg T.σ _).trans (congrArg Neg.neg hx)
  inv_mem' := fun {_} hx => (map_inv₀ T.σ _).trans (congrArg Inv.inv hx)

theorem shift_fixed (a b) : T.shift (T.coords (a,b)) = T.coords (a,b) ↔
    T.σ a = a ∧ T.σ b = b := by
  rw [shift_apply, T.coords.injective.eq_iff,Prod.mk.injEq]

theorem fixed_tau {a} (h : T.σ a = a) : T.σ (T.τ a) = T.τ a := by
  have he := T.flip a
  rw [h] at he
  exact (T.σ.symm_apply_eq.mp he.symm).symm

theorem shift_right {y : T.A} (h : T.shift y = y) (x : T.A) :
    T.shift (x*y) = T.shift x * y := by
  obtain ⟨⟨a,b⟩,rfl⟩ := T.coords.surjective x
  obtain ⟨⟨d,e⟩,rfl⟩ := T.coords.surjective y
  obtain ⟨hd,he⟩ := (T.shift_fixed d e).mp h
  rw [coords_mul,shift_apply,shift_apply,coords_mul]
  simp only [map_add,map_mul,T.fixed_tau he,T.fixed_tau hd,hd,he,T.fixed]

theorem inv_fixed {a : T.A} (h : T.shift a = a) : T.shift a⁻¹ = a⁻¹ := by
  by_cases hn : a = 0
  · simp [hn]
  apply mul_right_cancel₀ hn
  rw [← T.shift_right h,inv_mul_cancel₀ hn,T.shift_one]

def Δ : Subfield T.A where
  carrier := {x | T.shift x = x}
  zero_mem' := map_zero _
  one_mem' := T.shift_one
  add_mem' := fun {_ _} hx hy => (map_add T.shift _ _).trans (congrArg₂ (· + ·) hx hy)
  mul_mem' := fun {x y} hx hy => (T.shift_right hy x).trans (congrArg (· * y) hx)
  neg_mem' := fun {_} hx => (map_neg T.shift _).trans (congrArg Neg.neg hx)
  inv_mem' := fun _ hx => T.inv_fixed hx

theorem mem_delta (a b : T.E) :
    T.f a + T.f b * T.s₀ ∈ T.Δ ↔ a ∈ T.fixedField ∧ b ∈ T.fixedField :=
  T.shift_fixed a b

theorem delta_decomposition (x : T.A) :
    x ∈ T.Δ ↔ ∃ a ∈ T.fixedField, ∃ b ∈ T.fixedField, x = T.f a + T.f b * T.s₀ := by
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩,he⟩ := T.coords.surjective x
    have hh := (T.mem_delta a b).mp (by rw [← T.coords_apply,he]; exact hx)
    exact ⟨a,hh.1,b,hh.2,he.symm⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact (T.mem_delta a b).mpr ⟨ha,hb⟩

theorem delta_commute (d : T.Δ) (r : T.R) (x : T.A) :
    r • (x*d.val) = (r • x)*d.val := by
  induction r using T.R_induct generalizing x with
  | ha a => rw [smul_A,smul_A,mul_assoc]
  | ht => rw [smul_t,smul_t,T.shift_right d.prop]
  | hadd a b ha hb => rw [add_smul,add_smul,ha,hb,add_mul]
  | hmul a b ha hb => rw [mul_smul,mul_smul,hb,ha]

open MulOpposite

instance rightModule : Module T.Δᵐᵒᵖ T.A := Module.compHom T.A T.Δ.subtype.op

theorem right_smul (d : T.Δᵐᵒᵖ) (x : T.A) : d • x = x * d.unop.val := rfl

instance commute : SMulCommClass T.Δᵐᵒᵖ T.R T.A :=
  ⟨fun d r x => (T.delta_commute d.unop r x).symm⟩

def operator (r : T.R) : T.A →ₗ[T.Δᵐᵒᵖ] T.A where
  toFun x := r • x
  map_add' _ _ := smul_add _ _ _
  map_smul' a x := T.delta_commute a.unop r x

def onRight (d : T.Δᵐᵒᵖ) : Module.End T.R T.A where
  toFun x := x*d.unop.val
  map_add' _ _ := add_mul _ _ _
  map_smul' r x := (T.delta_commute d.unop r x).symm

def rightHom : T.Δᵐᵒᵖ →+* Module.End T.R T.A where
  toFun := T.onRight
  map_zero' := LinearMap.ext (fun x => mul_zero x)
  map_one' := LinearMap.ext (fun x => mul_one x)
  map_add' a b := LinearMap.ext (fun x => mul_add x a.unop.val b.unop.val)
  map_mul' a b := LinearMap.ext (fun x => (mul_assoc x b.unop.val a.unop.val).symm)

theorem end_apply (l : Module.End T.R T.A) (x : T.A) : l x = x*l 1 := by
  rw [← T.smul_A,← map_smul,T.smul_A,mul_one]

theorem end_delta (l : Module.End T.R T.A) : l 1 ∈ T.Δ := by
  change T.shift (l 1) = l 1
  rw [← T.smul_t,← map_smul,T.t_one]

def endomorphisms : T.Δᵐᵒᵖ ≃+* Module.End T.R T.A :=
  RingEquiv.ofBijective T.rightHom ⟨by
    intro x y he
    apply unop_injective
    apply Subtype.ext
    have hh : 1*x.unop.val = 1*y.unop.val := DFunLike.congr_fun he 1
    rwa [one_mul,one_mul] at hh, fun l =>
      ⟨op ⟨l 1,T.end_delta l⟩,LinearMap.ext fun x => (T.end_apply l x).symm⟩⟩

theorem endomorphisms_apply (d : T.Δ) (x : T.A) :
    T.endomorphisms (op d) x = x * d.val := rfl

end Twins
end
end FreeCenter
