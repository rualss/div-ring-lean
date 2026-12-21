module

public import FreeCenter.Module.Factor
public import Mathlib.RingTheory.SimpleModule.Basic

/-! The simple module V, its cyclic quotient presentation and the
classification of all simple modules in `prop:module`(a). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


instance simple : IsSimpleModule T.R T.A := by
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  refine ⟨inferInstance,fun x hx y => ⟨T.i₀ (y*x⁻¹),?_⟩⟩
  rw [LinearMap.toSpanSingleton_apply,T.smul_A,inv_mul_cancel_right₀ hx]

variable {V : Type w} [AddCommGroup V] [Module T.R V]

theorem annihilator {v : V} (hv : v ≠ 0) (h : T.δ • v = 0) :
    (LinearMap.toSpanSingleton T.R V v).ker = Ideal.span {T.δ} := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.toSpanSingleton_apply,Ideal.mem_span_singleton']
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := T.alt.left_euclidean T.delta_ne x
    by_cases hz : x - a*T.δ = 0
    · exact ⟨a,(sub_eq_zero.mp hz).symm⟩
    have hh := ha.resolve_left hz
    rw [T.delta_degree] at hh
    obtain ⟨u,hu⟩ := (T.alt.unit_iff hz).mpr (by omega)
    exact False.elim (T.unit_smul_ne u hv (by
      rw [hu,sub_smul,hx,mul_smul,h,smul_zero,sub_zero]))
  · rintro ⟨a,rfl⟩
    rw [mul_smul,h,smul_zero]

def cyclic [IsSimpleModule T.R V] {v : V} (hv : v ≠ 0) (h : T.δ • v = 0) :
    (T.R ⧸ Ideal.span {T.δ}) ≃ₗ[T.R] V :=
  (Submodule.quotEquivOfEq _ _ (T.annihilator hv h).symm).trans
    ((LinearMap.toSpanSingleton T.R V v).quotKerEquivOfSurjective
      (IsSimpleModule.toSpanSingleton_surjective _ hv))

/-- The quotient isomorphism sends the class of 1 to 1. -/
def quotient : (T.R ⧸ Ideal.span {T.δ}) ≃ₗ[T.R] T.A :=
  T.cyclic (v := 1) one_ne_zero T.minus_one

theorem quotient_apply (x : T.R) : T.quotient (Submodule.Quotient.mk x) = x • (1 : T.A) := rfl

variable [IsSimpleModule T.R V]

theorem killed_in_simple (v : V) : ∃ r : T.R, r ≠ 0 ∧ r • v = 0 := by
  by_cases h : T.δ • v = 0
  · exact ⟨_,T.delta_ne,h⟩
  obtain ⟨b,hb⟩ := IsSimpleModule.toSpanSingleton_surjective T.R h v
  exact ⟨b*T.δ-1,sub_ne_zero.mpr (T.delta_left b),
    by rw [sub_smul,one_smul,mul_smul,show b • _ = v from hb,sub_self]⟩

theorem fixed_in_simple (h : DifferenceClosed T.σ) (V : Type w)
    [AddCommGroup V] [Module T.R V] [IsSimpleModule T.R V] :
    ∃ v : V, v ≠ 0 ∧ T.δ • v = 0 := by
  have := IsSimpleModule.nontrivial T.R V
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨r,hr,he⟩ := T.killed_in_simple v
  obtain ⟨n,p,hp,hm⟩ := T.polynomial_multiple hr
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hm
  exact T.killed_by_delta h n p hp v hv (by rw [← ha,mul_smul,he,smul_zero])

/-- No cardinality bound on a competing simple module. -/
theorem unique_simple (h : DifferenceClosed T.σ) (V : Type w)
    [AddCommGroup V] [Module T.R V] [IsSimpleModule T.R V] :
    Nonempty (T.A ≃ₗ[T.R] V) := by
  obtain ⟨v,hv,he⟩ := T.fixed_in_simple h V
  exact ⟨T.quotient.symm.trans (T.cyclic hv he)⟩

end Twins
end
end FreeCenter
