module

public import FreeCenter.Module.Opposite

/-! All parts of `prop:module`, including the right side, with the
degree, generator and fixed subfields identified across reversal. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open MulOpposite

theorem fixed_scalar {x : T.E} (h : x ∈ T.fixedField) : T.f x ∈ T.Δ :=
  (T.shift_scalar x).trans (congrArg T.f h)

theorem fixed_s : (T.s₀ : T.A) ∈ T.Δ := by
  have he := (T.mem_delta 0 1).mpr ⟨zero_mem _,one_mem _⟩
  simpa only [map_zero,map_one,one_mul,zero_add] using he

theorem reverse_fixed (x : T.A) : op x ∈ T.opposite.Δ ↔ x ∈ T.Δ := by
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,he⟩ := (T.opposite.delta_decomposition _).mp hx
    change op x = op (T.f (unop a)) + op (T.f (unop b)) * op (↑T.s₀⁻¹ : T.A) at he
    rw [← op_mul,← op_add,op_inj,Units.val_inv_eq_inv_val] at he
    rw [he]
    exact add_mem (T.fixed_scalar (congrArg unop ha))
      (mul_mem (inv_mem T.fixed_s) (T.fixed_scalar (congrArg unop hb)))
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := (T.delta_decomposition _).mp hx
    rw [op_add,op_mul]
    have hs : op (T.s₀ : T.A) ∈ T.opposite.Δ := by
      have hh := inv_mem T.opposite.fixed_s
      change (op (↑T.s₀⁻¹ : T.A))⁻¹ ∈ T.opposite.Δ at hh
      rw [← op_inv,Units.val_inv_eq_inv_val,inv_inv] at hh
      exact hh
    exact add_mem (T.opposite.fixed_scalar (x := op a) (congrArg op ha))
      (mul_mem hs (T.opposite.fixed_scalar (x := op b) (congrArg op hb)))

theorem reverse_delta_degree : T.alt.degree (T.reverse T.opposite.δ).unop = 1 := by
  have he : (↑T.t⁻¹ : T.R)-1 = (↑(-T.t⁻¹) : T.R) * T.δ := by
    rw [δ,Units.val_neg,neg_mul,mul_sub,Units.inv_mul,mul_one,neg_sub]
  rw [reverse_delta,unop_op,he,T.alt.degree_left_unit _ T.delta_ne,T.delta_degree]

theorem reverse_degree (h : DifferenceClosed T.σ) (x : T.opposite.R) (hx : x ≠ 0) :
    T.alt.degree (T.reverse x).unop = T.opposite.alt.degree x := by
  let U := T.opposite
  have hn (a) (ha : a ≠ 0) : (T.reverse a).unop ≠ 0 :=
    fun he => ha ((map_eq_zero_iff T.reverse T.reverse.injective).mp (congrArg op he))
  have hu (u : U.Rˣ) : T.alt.degree (T.reverse u).unop = 0 :=
    (T.alt.unit_iff (hn u u.ne_zero)).mp (u.isUnit.map T.reverse).unop
  refine U.factor_induction (T.opposite_closed h) (C := fun y =>
    T.alt.degree (T.reverse y).unop = U.alt.degree y) ?_ ?_ x hx
  · intro u; rw [hu,(U.alt.unit_iff u.ne_zero).mp u.isUnit]
  · intro u y hy ih
    rw [U.step_degree u hy,map_mul,unop_mul,T.alt.degree_mul (hn _ hy)
      (hn _ (U.alt.mul_ne u.ne_zero U.delta_ne)),ih,map_mul,unop_mul,
      T.alt.degree_mul (hn _ U.delta_ne) (hn _ u.ne_zero),hu,add_zero]
    rw [show T.alt.degree (T.reverse U.δ).unop = 1 from T.reverse_delta_degree]

/-- The noncommutative endomorphism ring is stated with its right
multiplication convention. The competing simple module can be in an
arbitrary universe. -/
structure ModuleResults : Prop where
  simple : IsSimpleModule T.R T.A
  quotient : ∃ e : (T.R ⧸ Ideal.span {T.δ}) ≃ₗ[T.R] T.A,
    ∀ x, e (Submodule.Quotient.mk x) = x • (1 : T.A)
  unique : ∀ (V : Type w) [AddCommGroup V] [Module T.R V] [IsSimpleModule T.R V],
    Nonempty (T.A ≃ₗ[T.R] V)
  factors : ∀ x : T.R, x ≠ 0 → ∃ (u : T.Rˣ) (l : List T.Rˣ), l.length = T.alt.degree x ∧
    x = u * (l.map (fun v : T.Rˣ => (↑v⁻¹ : T.R)*T.δ*v)).prod
  endos : ∃ e : T.Δᵐᵒᵖ ≃+* Module.End T.R T.A, ∀ (d : T.Δ) x, e (op d) x = x*d.val
  kernels : ∀ x : T.R, x ≠ 0 → Function.Surjective (T.operator x) ∧ T.Nullity x (T.alt.degree x)
  inclusion : ∀ (x y : T.R), y ≠ 0 →
    (Ideal.span {x} ≤ Ideal.span {y} ↔ (T.operator y).ker ≤ (T.operator x).ker)
  injective : Module.Injective T.R T.A

theorem module_results (h : DifferenceClosed T.σ) : ModuleResults.{u,v,w} T :=
  ⟨T.simple,⟨T.quotient,T.quotient_apply⟩,T.unique_simple h,T.factorization h,
    ⟨T.endomorphisms,T.endomorphisms_apply⟩,fun _ => T.operator_properties h,
    fun _ _ => T.ideal_iff_kernel h,T.injective h⟩

/-- `prop:module`(a–d) on both sides. The second ring is explicitly
identified with Rᵐᵒᵖ by reverse. Its distinguished t is the opposite
of the inverse, and the same χ counts the factors. -/
theorem both_modules (h : DifferenceClosed T.σ) :
    ModuleResults.{u,v,w} T ∧ ModuleResults.{u,v,w} T.opposite ∧
    T.reverse T.opposite.t = op (↑T.t⁻¹ : T.R) ∧
    (∀ x, op x ∈ T.opposite.Δ ↔ x ∈ T.Δ) ∧
    ∀ x : T.opposite.R, x ≠ 0 → T.alt.degree (T.reverse x).unop = T.opposite.alt.degree x :=
  ⟨T.module_results h,T.opposite.module_results (T.opposite_closed h),T.reverse_t,
    T.reverse_fixed,T.reverse_degree h⟩

end Twins

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

/-- Application to the actual construction, on either side. -/
theorem Limits.both_modules (L : Limits I) [Nonempty ι] :
    Twins.ModuleResults.{u,v,z} L.twins ∧ Twins.ModuleResults.{u,v,z} L.twins.opposite :=
  ⟨L.twins.module_results L.difference_closed,
    L.twins.opposite.module_results L.difference_closed.opposite⟩

end
end FreeCenter
