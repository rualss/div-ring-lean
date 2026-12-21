module

public import FreeCenter.Recovery.C
public import FreeCenter.Graph.Parameters

/-! Theorem A and equivalence (A1), `thm:A`, for the same model
as Theorems 1–8. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Model

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] (M : Model.{u} k C)


open Recovery

variable {V L : Type*} [DivisionRing V] [Algebra k V] [DivisionRing L]
    (Φ : projectiveCommutator M.D →* ProjectiveUnits L) (hi : Function.Injective Φ)
    (ha : AlmostSubnormal Φ.range)

theorem ring_generating : Orientation.RingGenerating M.N.subtype := by
  have he : Set.range (fun x : M.N => (x.val : M.D)) = Units.val '' (M.N : Set M.Dˣ) := by
    ext x
    exact ⟨fun ⟨a,h⟩ => ⟨a.val,a.prop,h⟩,fun ⟨a,ha,he⟩ => ⟨⟨a,ha⟩,he⟩⟩
  rw [Orientation.RingGenerating]
  exact he.symm ▸ M.fields.ring_N M.L.rich

theorem witness : Orientation.Witness M.N.subtype := by
  let c := M.L.c
  have ht : TransUnit k c := M.L.c_trans
  have hn : 1 + (c : M.E) ≠ 0 := fun he => transcendental_not_scalar M.L.c_trans
    (by change (c : M.E) ∈ _; rw [eq_neg_of_add_eq_zero_right he]; exact neg_mem (one_mem _))
  refine ⟨M.eUnits c,M.eUnits (Units.mk0 _ hn),TransUnit.cube
    (show TransUnit k (M.fields.inU c) from (transcendental_map_iff M.fields.inE).mpr ht),?_⟩
  exact (map_add M.fields.inE 1 (c : M.E)).trans (by rw [map_one]; rfl)

include hi ha in
theorem reconstruct :
    ∃! ψ : Orientation M.D L, ∀ x : M.N,
      Φ (derivedProject M.D x) = project L (Orientation.theta ψ x.val) := by
  have := M.perfect
  exact (M.setting Φ hi ha).reconstruction M.componentE M.ring_generating (M.glue Φ hi ha)

theorem image_of_orientation (ψ : Orientation M.D L)
    (h : ∀ x : M.N, Φ (derivedProject M.D x) = project L (Orientation.theta ψ x.val)) :
    Φ.range = projectiveCommutator L := by
  let e := Orientation.theta ψ
  have he : M.N.map e.toMonoidHom = commutator Lˣ := by
    rw [N,Twins.N,map_commutator_eq,MonoidHom.range_eq_top.mpr e.surjective]
    rfl
  have hh : Φ.comp (derivedProject M.D) = (project L).comp (e.toMonoidHom.comp M.N.subtype) :=
    MonoidHom.ext h
  have hr := congrArg MonoidHom.range hh
  rwa [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr (derivedProject_surjective M.D),
    Subgroup.map_top,MonoidHom.range_comp,MonoidHom.range_comp,Subgroup.range_subtype,he,
    map_commutator_project] at hr

include hi ha in
theorem theorem_A :
    (∃! ψ : Orientation M.D L, ∀ x : M.N,
      Φ (derivedProject M.D x) = project L (Orientation.theta ψ x.val)) ∧
    Φ.range = projectiveCommutator L := by
  have he := M.reconstruct Φ hi ha
  obtain ⟨ψ,hψ⟩ := he.exists
  exact ⟨he,M.image_of_orientation Φ ψ hψ⟩

theorem A1 (L : Type*) [DivisionRing L] :
    Nonempty (projectiveCommutator M.D ≃* projectiveCommutator L) ↔
      Nonempty (L ≃+* M.D) ∨ Nonempty (L ≃+* M.Dᵐᵒᵖ) := by
  rw [← Orientation.nonempty_iff]
  constructor
  · rintro ⟨e⟩
    let p := (projectiveCommutator L).subtype.comp e.toMonoidHom
    have hi : Function.Injective p := Subtype.val_injective.comp e.injective
    have ha : AlmostSubnormal p.range := by
      unfold p
      rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr e.surjective,Subgroup.map_top,
        Subgroup.range_subtype]
      exact .step le_top .top (.inl Subgroup.normal_subgroupOf)
    obtain ⟨ψ,_⟩ := (M.reconstruct p hi ha).exists
    exact ⟨ψ⟩
  rintro ⟨ψ⟩
  exact ⟨Graph.derived (projEquiv (Orientation.theta ψ))⟩

end Model
end
end FreeCenter
