module

public import FreeCenter.Trans.Result
public import FreeCenter.Density.Result

/-! Bass stable rank one, `thm:ring`(a). Both choices of side are
included, with a two-sided unit as the resulting first entry. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section




variable {R : Type*} [Ring R]

def LeftStableOne (R : Type*) [Ring R] : Prop :=
  ∀ f g : R, Ideal.span {f} ⊔ Ideal.span {g} = ⊤ → ∃ t, IsUnit (f+t*g)

def RightStableOne (R : Type*) [Ring R] : Prop :=
  ∀ f g a b : R, f*a + g*b = 1 → ∃ t, IsUnit (f+g*t)

theorem LeftStableOne.reduce (h : LeftStableOne R) {f g a b : R} (he : a*f+b*g = 1) :
    ∃ t, IsUnit (f+t*g) :=
  h _ _ ((Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr
    ⟨_,Ideal.mem_span_singleton'.mpr ⟨a,rfl⟩,_,Ideal.mem_span_singleton'.mpr ⟨b,rfl⟩,he⟩))

theorem LeftStableOne.right [IsDedekindFiniteMonoid R] (h : LeftStableOne R) :
    RightStableOne R := by
  intro f g a b he
  obtain ⟨t,u,hu⟩ := h.reduce (show a*f+1*(1-a*f) = 1 by rw [one_mul,add_sub_cancel])
  let v := f + (1-f*a)*t
  have hc : v*(1-a*f) = (1-f*a)*u := by
    have hh : f*(1-a*f) = (1-f*a)*f := by rw [mul_one_sub,one_sub_mul,mul_assoc]
    rw [show v = f + _ from rfl,add_mul,hh,mul_assoc (1-f*a),← mul_add,hu]
  have hv : IsUnit v := by
    apply IsUnit.of_mul_eq_one (a+(1-a*f)*(↑u⁻¹ : R)*(1-t*a))
    rw [mul_add,← mul_assoc,← mul_assoc,hc,Units.mul_inv_cancel_right]
    change (f+(1-f*a)*t)*a + _ = _
    rw [add_mul,mul_assoc (1-f*a),mul_one_sub,add_assoc,add_sub_cancel,add_sub_cancel]
  exact ⟨b*t,by rw [← mul_assoc,eq_sub_of_add_eq' he]; exact hv⟩

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)

/-- Every injective Δ-linear map on a finite subspace agrees there
with an actual unit of R. -/
theorem extend_finite (ht : T.UnitTransitive)
    (W : Submodule T.Δᵐᵒᵖ T.A) [Module.Finite T.Δᵐᵒᵖ W]
    (l : W →ₗ[T.Δᵐᵒᵖ] T.A) (hl : Function.Injective l) :
    ∃ u : T.Rˣ, ∀ w : W, (u : T.R) • w.val = l w := by
  let B := Module.finBasis T.Δᵐᵒᵖ W
  obtain ⟨u,hu⟩ := ht (W.subtype ∘ B) (l ∘ B)
    (B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr W.subtype_injective))
    (B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hl))
  have he : (T.operator u).domRestrict W = l := B.ext hu
  exact ⟨u,LinearMap.congr_fun he⟩

theorem bass_left (h : T.Rich) (ht : T.UnitTransitive) : LeftStableOne T.R := by
  intro f g he
  obtain ⟨_,ha,_,hb,he'⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp he)
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton'.mp hb
  by_cases hg : g = 0
  · rw [hg,mul_zero,add_zero] at he'
    exact ⟨0,by rw [zero_mul,add_zero]; exact IsUnit.of_mul_eq_one a (mul_eq_one_comm.mp he')⟩
  let W := (T.operator g).ker
  have : Module.Finite T.Δᵐᵒᵖ W := (T.operator_properties h.diff hg).2.1
  let l := (T.operator f).domRestrict W
  have hl : Function.Injective l := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hz : f • w.val = 0 := hw
    have he := congrArg (fun r : T.R => r • w.val) he'
    rw [add_smul,mul_smul,mul_smul,hz,show g • w.val = 0 from w.prop,smul_zero,smul_zero,
      zero_add,one_smul] at he
    exact Subtype.ext he.symm
  obtain ⟨u,hu⟩ := T.extend_finite ht W l hl
  have hm : Ideal.span {(u : T.R) - f} ≤ Ideal.span {g} := by
    apply (T.ideal_iff_kernel h.diff hg).mpr
    intro v hv
    rw [LinearMap.mem_ker,operator_apply,sub_smul,sub_eq_zero]
    exact hu ⟨v,hv⟩
  obtain ⟨t,heq⟩ := Ideal.mem_span_singleton'.mp (hm (Ideal.subset_span (Set.mem_singleton _)))
  exact ⟨t,by rw [heq,add_sub_cancel]; exact u.isUnit⟩

theorem bass (h : T.Rich) (ht : T.UnitTransitive) : LeftStableOne T.R ∧ RightStableOne T.R :=
  ⟨T.bass_left h ht,(T.bass_left h ht).right⟩

end Twins
end
end FreeCenter
