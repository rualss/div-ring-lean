module

public import FreeCenter.Recovery.A

/-! Mapping the finite-index links of a chain and going down to a
derived subgroup, for `thm:B` and `cor:B1`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace AlmostSubnormal

variable {G H : Type*} [Group G] [Group H]


theorem image_step (f : G →* H) {A B : Subgroup G} (h : A ≤ B) :
    (A.subgroupOf B).map (f.subgroupMap B) = (A.map f).subgroupOf (B.map f) := by
  apply Subgroup.map_injective (B.map f).subtype_injective
  rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.map_mono h),Subgroup.map_map]
  change Subgroup.map (f.comp B.subtype) (A.subgroupOf B) = _
  rw [← Subgroup.map_map,Subgroup.map_subgroupOf_eq_of_le h]

theorem image {A : Subgroup G} (h : AlmostSubnormal A) {f : G →* H}
    (hf : Function.Surjective f) : AlmostSubnormal (A.map f) := by
  induction h with
  | top => rw [Subgroup.map_top,MonoidHom.range_eq_top.mpr hf]; exact .top
  | step h _ l ih =>
    refine .step (Subgroup.map_mono h) ih ?_
    rw [← image_step f h]
    rcases l with hn|hf
    · exact Or.inl (hn.map _ (f.subgroupMap_surjective _))
    exact Or.inr (Subgroup.FiniteIndex.map_of_surjective _ (f.subgroupMap_surjective _))

theorem normal (A : Subgroup G) [A.Normal] : AlmostSubnormal A :=
  .step le_top .top (.inl Subgroup.normal_subgroupOf)

theorem derived {A : Subgroup G} (h : AlmostSubnormal A) : AlmostSubnormal ⁅A,A⁆ := by
  have he : (commutator A).map A.subtype = ⁅A,A⁆ := by
    rw [map_commutator_eq,Subgroup.range_subtype]
  apply step (Subgroup.commutator_le_self A) h
  left
  have hh : (⁅A,A⁆).subgroupOf A = commutator A := by
    apply Subgroup.map_injective A.subtype_injective
    rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.commutator_le_self A),he]
  rw [hh]
  infer_instance

end AlmostSubnormal
end
end FreeCenter
