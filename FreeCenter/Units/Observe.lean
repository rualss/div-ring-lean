module

public import FreeCenter.Units.Parallel

/-! The two-vector observation `lem:observe`. All subspaces are
right Δ-subspaces, represented as modules over its opposite. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Independence

theorem infinite_module (h : T.Rich) : ¬Module.Finite T.Δᵐᵒᵖ T.A := by
  intro hf
  have hi := LinearMap.injective_iff_surjective.mpr (T.delta_surjective h.diff)
  apply (one_ne_zero : (1 : T.A) ≠ 0)
  exact hi (T.minus_one.trans (map_zero _).symm)

theorem infinite_quotient (h : T.Rich)
    (W : Submodule T.Δᵐᵒᵖ T.A) [Module.Finite T.Δᵐᵒᵖ W] :
    ¬ Module.Finite T.Δᵐᵒᵖ (T.A ⧸ W) :=
  fun _ => T.infinite_module h (Module.Finite.of_submodule_quotient W)

theorem finite_image (h : T.Rich) {a : T.R}
    (W : Submodule T.Δᵐᵒᵖ T.A) [Module.Finite T.Δᵐᵒᵖ W]
    (he : ∀ v : T.A, a • v ∈ W) : a = 0 := by
  by_contra ha
  have hs := (T.operator_properties h.diff ha).1
  apply T.infinite_module h
  apply Module.Finite.of_surjective W.subtype
  intro v
  obtain ⟨x,rfl⟩ := hs v
  exact ⟨⟨_,he x⟩,rfl⟩

theorem central_fraction {p q : T.R} (hq : q ≠ 0)
    (he : ∀ a : T.R, p*a*q = q*a*p) : T.ofR p * (T.ofR q)⁻¹ ∈ ringCenter T.D := by
  have hn := (map_ne_zero_iff T.ofR T.full.injective).mpr hq
  have hpq : Commute (T.ofR p) (T.ofR q) := by
    have := he 1
    rw [mul_one,mul_one] at this
    exact (show Commute p q from this).map T.ofR
  have hc (a : T.R) : Commute (T.ofR a) (T.ofR p * (T.ofR q)⁻¹) := by
    have hh := congrArg T.ofR (he a)
    simp only [map_mul] at hh
    change T.ofR a * _ = _ * T.ofR a
    rw [hpq.inv_right₀.eq,mul_assoc (T.ofR q)⁻¹]
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel_left₀ hn,← hpq.inv_right₀.eq,← mul_assoc,← mul_assoc,
      mul_inv_eq_iff_eq_mul₀ hn]
    exact hh.symm
  apply mem_ringCenter.mpr
  intro x
  obtain ⟨a,b,ha,hb⟩ := T.right_fractions x
  have hz := (map_ne_zero_iff T.ofR T.full.injective).mpr ha
  rw [← (mul_inv_eq_iff_eq_mul₀ hz).mpr hb.symm]
  exact ((hc b).mul_left (hc a).inv_left₀).eq

theorem observe_central (h : T.Rich) (p q : T.R)
    (hn : T.ofR p * (T.ofR q)⁻¹ ∉ ringCenter T.D)
    (W : Submodule T.Δᵐᵒᵖ T.A) [Module.Finite T.Δᵐᵒᵖ W] :
    ∃ v : T.A, Mod W (p • v) (q • v) := by
  have hp : p ≠ 0 := by rintro rfl; apply hn; rw [map_zero,zero_mul]; exact zero_mem _
  have hq : q ≠ 0 := by rintro rfl; apply hn; rw [map_zero,inv_zero,mul_zero]; exact zero_mem _
  by_contra! hdep
  obtain ⟨c,hc⟩ := parallel (T.infinite_quotient h W) (W.mkQ.comp (T.operator p))
    (W.mkQ.comp (T.operator q)) (W.mkQ_surjective.comp (T.operator_properties h.diff hp).1) hdep
  have hd (v : T.A) : q • v - c • (p • v) ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ _ = _
    rw [map_sub,map_smul W.mkQ c,sub_eq_zero]
    exact hc v
  apply hn
  apply T.central_fraction hq
  intro a
  apply sub_eq_zero.mp
  apply T.finite_image h (W.map (T.operator (p*a)) ⊔ W)
  intro v
  have h₁ : T.operator (p*a) (q • v - c • (p • v)) ∈ W.map (T.operator (p*a)) :=
    Submodule.mem_map.mpr ⟨_,hd v,rfl⟩
  have he := sub_mem (Submodule.mem_sup_left (T := W) h₁)
    (Submodule.mem_sup_right (hd (a • (p • v))))
  rw [map_sub,map_smul (T.operator (p*a)) c] at he
  simp only [operator_apply,mul_smul,sub_sub_sub_cancel_right] at he
  simpa only [sub_smul,mul_smul] using he

def Observation : Prop := ∀ p q : T.R,
  T.ofR p * (T.ofR q)⁻¹ ∉ (algebraMap k T.D).fieldRange →
  ∀ (W : Submodule T.Δᵐᵒᵖ T.A) [Module.Finite T.Δᵐᵒᵖ W],
    ∃ v : T.A, Mod W (p • v) (q • v)

theorem observation (h : T.Rich) (hc : ringCenter T.D = (algebraMap k T.D).fieldRange) :
    T.Observation := fun p q hn => T.observe_central h p q (by rwa [hc])

end Twins

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

theorem Limits.observe (L : Limits I) [Nonempty ι] : L.twins.Observation :=
  L.twins.observation L.rich L.center

end
end FreeCenter
