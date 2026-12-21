module

public import FreeCenter.Recovery.Standard

/-! Theorem C, `thm:C`. The two division rings and the base field
can be in arbitrary universes. By EC.unit_center the denominator
of ProjectiveUnits V is precisely kˣ. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


variable {L : Type w} [DivisionRing L]

open Recovery

theorem all_units_generate (V : Type*) [DivisionRing V] :
    Orientation.RingGenerating (MonoidHom.id Vˣ) := by
  apply top_unique
  intro x _
  by_cases hx : x = 0
  · rw [hx]; exact zero_mem _
  exact NonUnitalSubring.subset_closure ⟨Units.mk0 _ hx,rfl⟩

namespace EC

variable (h : EC k V) {t : Vˣ} (ht : TransUnit k t)
    (Φ : ProjectiveUnits V →* ProjectiveUnits L) (hi : Function.Injective Φ)
    (ha : AlmostSubnormal Φ.range)

include ht in
theorem embeds : (h.setting Φ hi ha).Embeds := by
  let S := h.setting Φ hi ha
  let P := h.component ht
  rcases h.additive ht Φ hi ha with h₁|h₁
  · obtain ⟨f,hf,_,he⟩ := h₁
    left
    refine ⟨f,hf,fun x => ?_⟩
    exact (S.project_lift P x).symm.trans (congrArg (project L) (Units.ext (he x).symm))
  obtain ⟨f,hf,_,he⟩ := h₁
  right
  refine ⟨f,hf,fun x => ?_⟩
  have hh : S.lift P x = (invOp L).symm (unitMap f x) :=
    (invOp L).eq_symm_apply.mpr (Units.ext (he x).symm)
  exact (S.project_lift P x).symm.trans (congrArg (project L) hh)

include h hi ha in
theorem reconstruct {x : V} (hx : Transcendental k x) :
    ∃! ψ : Orientation V L, ∀ a : Vˣ,
      Φ (project V a) = project L (Orientation.theta ψ a) := by
  have ht : TransUnit k (Units.mk0 x hx.ne_zero) := hx
  have := h.perfect
  exact (h.setting Φ hi ha).reconstruction (h.component ht)
    (all_units_generate V) (h.embeds ht Φ hi ha)

include h hi ha in
theorem theorem_C {x : V} (hx : Transcendental k x) :
    Function.Surjective Φ ∧ ∃! ψ : Orientation V L, ∀ a : Vˣ,
      Φ (project V a) = project L (Orientation.theta ψ a) := by
  have he := h.reconstruct Φ hi ha hx
  refine ⟨?_,he⟩
  obtain ⟨ψ,hψ,_⟩ := he
  intro y
  obtain ⟨z,rfl⟩ := (project_central L).onto y
  obtain ⟨a,rfl⟩ := (Orientation.theta ψ).surjective z
  exact ⟨_,hψ a⟩

end EC

/-- Literal center-field formulation. -/
theorem theorem_C (h : EC (Subring.center V) V)
    (ht : ∃ x : V, Transcendental (Subring.center V) x)
    (Φ : ProjectiveUnits V →* ProjectiveUnits L) (hi : Function.Injective Φ)
    (ha : AlmostSubnormal Φ.range) :
    Function.Surjective Φ ∧ ∃! ψ : Orientation V L, ∀ a : Vˣ,
      Φ (project V a) = project L (Orientation.theta ψ a) := by
  obtain ⟨_,hx⟩ := ht
  exact h.theorem_C Φ hi ha hx

end
end FreeCenter
