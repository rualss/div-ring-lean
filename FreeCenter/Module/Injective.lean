module

public import FreeCenter.Module.Kernels
public import Mathlib.Algebra.Module.Injective

/-! Principal ideals and the Baer criterion for `prop:module`(d). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Alternating

variable {E : Type u} {R : Type v} [DivisionRing E] [Ring R] [Nontrivial R]
  (T : Alternating E R)

include T in
theorem principal_left (J : Ideal R) : ∃ a : R, J = Ideal.span {a} := by
  classical
  by_cases h : J = ⊥
  · exact ⟨0,by simp [h]⟩
  have he : ∃ n, ∃ a ∈ J, a ≠ 0 ∧ T.degree a = n := by
    obtain ⟨a,ha,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact ⟨_,a,ha,hn,rfl⟩
  obtain ⟨a,ha,hn,hd⟩ := Nat.find_spec he
  refine ⟨a,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ha)⟩
  intro b hb
  obtain ⟨q,hq⟩ := T.left_euclidean hn b
  have hz : b-q*a = 0 := by
    by_contra heq
    have hm := Nat.find_min' he (m := T.degree (b-q*a))
      ⟨_,J.sub_mem hb (J.mul_mem_left _ ha),heq,rfl⟩
    rw [← hd] at hm
    exact (hq.resolve_left heq).not_ge hm
  exact Ideal.mem_span_singleton'.mpr ⟨_,(sub_eq_zero.mp hz).symm⟩

end Alternating

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)

theorem baer (h : DifferenceClosed T.σ) : Module.Baer T.R T.A := by
  intro J g
  obtain ⟨a,ha⟩ := T.alt.principal_left J
  have hm : a ∈ J := ha.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  by_cases hz : a = 0
  · refine ⟨0,?_⟩
    intro x hx
    have he : (⟨x,hx⟩ : J) = 0 := Subtype.ext (by
      rw [ha,hz,Ideal.span_singleton_eq_bot.mpr rfl] at hx
      exact hx)
    rw [he,map_zero,LinearMap.zero_apply]
  obtain ⟨y,hy⟩ := (T.operator_properties h hz).1 (g ⟨a,hm⟩)
  refine ⟨LinearMap.toSpanSingleton _ _ y,fun x hx => ?_⟩
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp (ha ▸ hx)
  have he : (⟨x,hx⟩ : J) = r • (⟨a,hm⟩ : J) := Subtype.ext hr.symm
  rw [LinearMap.toSpanSingleton_apply,he,map_smul,← hy,T.operator_apply,← mul_smul,hr]

theorem injective (h : DifferenceClosed T.σ) : Module.Injective T.R T.A :=
  (T.baer h).injective

end Twins
end
end FreeCenter
