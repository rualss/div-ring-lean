module

public import FreeCenter.Stable.Bass

/-! Transporting one kernel to another, `thm:ring`(b) and
`thm:units`, Steps 1 and 3. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Module

theorem unit_ratio (h : T.Rich) {f g : T.R} (hf : f ≠ 0) (hg : g ≠ 0)
    (hd : T.alt.degree f = T.alt.degree g) {u : T.Rˣ}
    (hu : ∀ a : T.A, g • a = 0 → f • ((u : T.R) • a) = 0) :
    ∃ v : T.Rˣ, f*u = v*g := by
  have hi : Ideal.span {f*u} ≤ Ideal.span {g} := by
    apply (T.ideal_iff_kernel h.diff hg).mpr
    intro x hx
    rw [LinearMap.mem_ker,operator_mul]
    exact hu _ hx
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp (hi (Ideal.subset_span (Set.mem_singleton _)))
  have hn := T.alt.mul_ne hf u.ne_zero
  have hb : a ≠ 0 := fun he => hn (ha.symm.trans (by rw [he,zero_mul]))
  have hd' := congrArg T.alt.degree ha
  rw [T.alt.degree_mul hb hg,T.alt.degree_unit,hd] at hd'
  have hv := (T.alt.unit_iff hb).mpr (by omega)
  exact ⟨hv.unit,ha.symm⟩

theorem kernel_basis (h : T.Rich) {f : T.R} (hf : f ≠ 0)
    {n : ℕ} (hn : T.alt.degree f = n) :
    ∃ B : Basis (Fin n) T.Δᵐᵒᵖ (T.operator f).ker,
      LinearIndependent T.Δᵐᵒᵖ ((T.operator f).ker.subtype ∘ B) := by
  obtain ⟨_,h₁,h₂⟩ := T.operator_properties h.diff hf
  let B := finBasisOfFinrankEq T.Δᵐᵒᵖ (T.operator f).ker (h₂.trans hn)
  exact ⟨B,B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))⟩

theorem unit_ratio_basis (h : T.Rich) {f g : T.R} (hf : f ≠ 0) (hg : g ≠ 0)
    (hd : T.alt.degree f = T.alt.degree g) {u : T.Rˣ}
    {J : Type*} (B : Basis J T.Δᵐᵒᵖ (T.operator g).ker)
    (hu : ∀ j, (u : T.R) • (B j).val ∈ (T.operator f).ker) :
    ∃ v : T.Rˣ, f*u = v*g := by
  apply T.unit_ratio h hf hg hd
  have he : (T.operator (f*u)).domRestrict (T.operator g).ker = 0 := by
    apply B.ext
    intro i
    rw [LinearMap.domRestrict_apply,operator_mul]
    exact hu i
  exact fun a ha => (T.operator_mul _ _ a).symm.trans (LinearMap.congr_fun he ⟨a,ha⟩)

theorem equivalent (h : T.Rich) (ht : T.UnitTransitive)
    {f g : T.R} (hf : f ≠ 0) (hg : g ≠ 0) (hd : T.alt.degree f = T.alt.degree g) :
    ∃ u v : T.Rˣ, f*u = v*g := by
  obtain ⟨B,hB⟩ := T.kernel_basis h hf hd
  obtain ⟨C,hC⟩ := T.kernel_basis h hg rfl
  obtain ⟨u,hu⟩ := ht _ _ hC hB
  refine ⟨u,T.unit_ratio_basis h hf hg hd C (fun j => ?_)⟩
  have he : (u : T.R) • (C j).val = (B j).val := hu j
  rw [he]
  exact (B j).prop

theorem delta_power (n : ℕ) : T.δ^n ≠ 0 ∧ T.alt.degree (T.δ^n) = n := by
  induction n with
  | zero => rw [pow_zero,T.alt.degree_one]; exact ⟨one_ne_zero,rfl⟩
  | succ n ih =>
    rw [pow_succ,T.alt.degree_mul ih.1 T.delta_ne,ih.2,delta_degree]
    exact ⟨T.alt.mul_ne ih.1 T.delta_ne,rfl⟩

theorem scalar_normal (h : T.Rich) (ht : T.UnitTransitive) {f : T.R} (hf : f ≠ 0) :
    ∃ u v : T.Rˣ, u*f*v = T.δ ^ T.alt.degree f := by
  obtain ⟨b,a,he⟩ := T.equivalent h ht hf (T.delta_power _).1 (T.delta_power _).2.symm
  exact ⟨a⁻¹,b,by rw [mul_assoc,he,Units.inv_mul_cancel_left]⟩

end Twins
end
end FreeCenter
