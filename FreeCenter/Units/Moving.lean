module

public import FreeCenter.Units.Tuples

/-! Any two right-independent tuples of the same length can be
matched by two R-unit conjugates of the chosen nonscalar unit.
See `thm:units`, Step 2. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Independence

variable {n : ℕ} {m : T.Rˣ}

theorem fresh (ho : T.Observation) (hm : T.inR m ∉ Scalars k T.D)
    (W : Submodule T.Δᵐᵒᵖ T.A) [Module.Finite T.Δᵐᵒᵖ W] (n : ℕ) :
    ∃ t : Fin n → T.A, Joint W t (T.operator m ∘ t) := by
  apply repeated
  intro U _
  have hn : T.ofR m * (T.ofR 1)⁻¹ ∉ (algebraMap k T.D).fieldRange := by
    rw [map_one,inv_one,mul_one]
    exact hm
  obtain ⟨v,hv⟩ := ho m 1 hn U
  rw [one_smul] at hv
  exact ⟨v,hv.swap⟩

theorem single_move (ht : T.UnitTransitive) (ho : T.Observation)
    (hm : T.inR m ∉ Scalars k T.D) {X Y : Fin n → T.A}
    (hi : Together T.Δᵐᵒᵖ X Y) :
    ∃ a : T.Rˣ, ∀ j, (MulAut.conj a m : T.Rˣ).val • X j = Y j := by
  obtain ⟨t,ht'⟩ := T.fresh ho hm ⊥ n
  obtain ⟨a,ha⟩ := ht.finite _ _ ht'.together hi
  refine ⟨a,fun j => ?_⟩
  have he : (a : T.R) • t j = X j := ha (.inl j)
  rw [MulAut.conj_apply,Units.val_mul,Units.val_mul,← he,mul_smul,← mul_smul (↑a⁻¹ : T.R),
    Units.inv_mul,one_smul,mul_smul]
  exact ha (.inr j)

theorem two_moves (ht : T.UnitTransitive) (ho : T.Observation) (hm : T.inR m ∉ Scalars k T.D)
    {X Y : Fin n → T.A} (hx : LinearIndependent T.Δᵐᵒᵖ X) (hy : LinearIndependent T.Δᵐᵒᵖ Y) :
    ∃ a b : T.Rˣ, ∀ j, (↑(MulAut.conj a m * MulAut.conj b m) : T.R) • X j = Y j := by
  have := Module.Finite.span_of_finite T.Δᵐᵒᵖ (Set.finite_range X)
  have := Module.Finite.span_of_finite T.Δᵐᵒᵖ (Set.finite_range Y)
  let W := Submodule.span T.Δᵐᵒᵖ (Set.range X) ⊔ Submodule.span T.Δᵐᵒᵖ (Set.range Y)
  obtain ⟨z,hz⟩ := T.fresh ho hm W n
  obtain ⟨b,hb⟩ := T.single_move ht ho hm (hz.auxiliary hx le_sup_left)
  obtain ⟨a,ha⟩ := T.single_move ht ho hm (hz.auxiliary hy le_sup_right).swap
  exact ⟨a,b,fun j => by rw [Units.val_mul,mul_smul,hb,ha]⟩

theorem correct_kernel (h : T.Rich) (ht : T.UnitTransitive) (ho : T.Observation)
    {f g : T.R} (hf : f ≠ 0) (hg : g ≠ 0) (hd : T.alt.degree f = T.alt.degree g)
    {x : T.N} (hx : x.val ∉ Scalars k T.D) :
    ∃ r v : T.Rˣ, ConjugateLength x 4 (T.inNR h r) ∧ f*r = v*g := by
  obtain ⟨m,hm,hl⟩ := T.short_unit h ht ho hx
  obtain ⟨B,hB⟩ := T.kernel_basis h hf hd
  obtain ⟨C,hC⟩ := T.kernel_basis h hg rfl
  obtain ⟨a,b,he⟩ := T.two_moves ht ho hm hC hB
  let r := MulAut.conj a m * MulAut.conj b m
  obtain ⟨v,hv⟩ := T.unit_ratio_basis h hf hg hd (u := r) C (by
    intro j
    rw [show (r : T.R) • (C j).val = (B j).val from he j]
    exact (B j).prop)
  refine ⟨r,v,?_,hv⟩
  have hk (a : T.Rˣ) : T.inNR h (MulAut.conj a m) = MulAut.conj (T.inNR h a) (T.inNR h m) := by
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,MulAut.conj_apply]
  unfold r
  rw [map_mul,hk,hk]
  exact (hl.conj _).mul (hl.conj _)

end Twins
end
end FreeCenter
