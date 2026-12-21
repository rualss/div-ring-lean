module

public import FreeCenter.Recovery.Unique

/-! Reconstruction after the lift to a division ring homomorphism
in one of the two orientations. See `base:stuth`, `thm:A`, `thm:C`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Recovery

open scoped commutatorElement

variable {k D G V L : Type*} [Field k] [DivisionRing D] [Algebra k D] [Group G]
    [DivisionRing V] [Algebra k V] [DivisionRing L]


namespace Setting
variable (S : Setting k D G L) (P : Component k V S.inc)

include P in
theorem witness : Orientation.Witness S.inc := by
  obtain ⟨t,ht⟩ := P.trans
  have hn : 1 + (t : V) ≠ 0 := fun h =>
    transcendental_not_scalar (show Transcendental k (t : V) from ht)
      (by rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem (one_mem _))
  let y := Units.mk0 _ hn
  refine ⟨P.j t,P.j y,?_,?_⟩
  · rw [P.units]
    exact TransUnit.cube (show TransUnit k (umap P.i t) from (transcendental_map_iff P.i).mpr ht)
  rw [P.units,P.units,umap_val,umap_val,Units.val_mk0,map_add,map_one]

def Embeds : Prop :=
  (∃ f : D →+* L, Function.Injective f ∧ ∀ x, S.Φ x = project L (unitMap f (S.inc x))) ∨
  (∃ f : D →+* Lᵐᵒᵖ, Function.Injective f ∧ ∀ x,
    S.Φ x = project L ((invOp L).symm (unitMap f (S.inc x))))

def Induces (ψ : Orientation D L) : Prop :=
  ∀ x, S.Φ x = project L (Orientation.theta ψ (S.inc x))

include P in
theorem reconstruction [Group.IsPerfect G] (hg : Orientation.RingGenerating S.inc)
    (h : S.Embeds) : ∃! ψ, S.Induces ψ := by
  have hn := S.nontrivial P
  have he : ∃ ψ, S.Induces ψ := by
    rcases h with ⟨f,hi,hf⟩ | ⟨f,hi,hf⟩
    · have hs := surjective _ _ f hf S.subnormal.1 hn
      let g := RingEquiv.ofBijective f ⟨hi,hs⟩
      exact ⟨.inl g,fun x => (hf x).trans (congrArg (project L) (Units.ext rfl))⟩
    · have hs := surjective_op _ _ f hf S.subnormal.1 hn
      let g := RingEquiv.ofBijective f ⟨hi,hs⟩
      exact ⟨.inr g,fun x => (hf x).trans
        (congrArg (project L ∘ (invOp L).symm) (Units.ext rfl))⟩
  obtain ⟨ψ,hψ⟩ := he
  refine ⟨ψ,hψ,fun ρ hρ => ?_⟩
  exact Orientation.rigid_projective S.inc hg (S.witness P) (fun x => (hρ x).symm.trans (hψ x))

end Setting
end Recovery
end
end FreeCenter
