module

public import FreeCenter.Quotients.B

/-! The two center equalities, the derived quotients and the
generation assertion in `thm:B`, lines 1716–1724. The embeddings
`Factors.ambient` specify the common ambient quotient for comparing
subgroups. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} {C : Type w} [Field k] [DivisionRing C] [Algebra k C]

namespace Factors

open QuotientGroup

variable {G : Type*} [Group G] {J Z : Subgroup G} [Z.Normal]

theorem center_image (hz : Z ≤ Subgroup.center G)
    (hc : Subgroup.centralizer ((⁅J,J⁆ : Subgroup G) : Set G) = Subgroup.center G) :
    (Subgroup.center (Factors.Quot J Z)).map (ambient J Z) =
      (Subgroup.center G ⊓ J).map (mk' Z) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,rfl⟩ := cls_surj _ _ x
    exact ⟨a.val,⟨(center_iff hz hc a).mp hx,a.prop⟩,rfl⟩
  rintro _ ⟨a,⟨ha,hj⟩,rfl⟩
  exact ⟨cls J Z ⟨a,hj⟩,cls_center ha,rfl⟩

end Factors

namespace Model

open Factors QuotientGroup

variable (M : Model.{u} k C) (m : ℕ)
variable {L : Type z} [DivisionRing L] {J W : Subgroup Lˣ} {Z : Subgroup M.Dˣ}
    [Z.Normal] [W.Normal] (e : Factors.Quot (M.Hm m) Z ≃* Factors.Quot J W)
    (hZ : Z ≤ Scalars k M.D) (hW : W ≤ Subgroup.center Lˣ) (ha : AlmostSubnormal J)

include hZ in
theorem level_center :
    (Subgroup.center (Factors.Quot (M.Hm m) Z)).map (ambient (M.Hm m) Z) =
      (Scalars k M.D).map (mk' Z) := by
  have hc : Subgroup.centralizer ((⁅M.Hm m,M.Hm m⁆ : Subgroup M.Dˣ) : Set M.Dˣ) =
      Subgroup.center M.Dˣ := by rw [derived_Hm]; exact M.centralizer_N
  rw [center_image (hZ.trans M.unit_center.ge) hc,inf_eq_left.mpr (M.center_le m),M.unit_center]

include e hZ hW ha in
theorem target_quotient_center :
    (Subgroup.center (Factors.Quot J W)).map (ambient J W) =
      (Subgroup.center Lˣ ⊓ J).map (mk' W) :=
  center_image hW (M.target_centralizer m e hZ hW ha)

include e in
theorem derived_factor :
    Nonempty (Factors.Quot M.N Z ≃* (⁅J,J⁆ : Subgroup Lˣ).map (mk' W)) := by
  let f := (M.raw m e).comp (M.includeN m)
  have hk : Z.subgroupOf M.N = f.ker := by
    ext x
    rw [MonoidHom.mem_ker,show f x = _ from MonoidHom.comp_apply _ _ _,raw_ker]
    rfl
  have hr : f.range = (⁅J,J⁆ : Subgroup Lˣ).map (mk' W) := by
    rw [show f = _ from rfl,MonoidHom.range_comp,← M.comm_Hm,map_commutator_eq,raw_range,
      Subgroup.map_commutator]
  exact ⟨(quotientMulEquivOfEq hk).trans ((quotientKerEquivRange f).trans
    (MulEquiv.subgroupCongr hr))⟩

include e hZ hW ha in
theorem projected_derived :
    Nonempty (projectiveCommutator M.D ≃* (⁅J,J⁆ : Subgroup Lˣ).map (project L)) := by
  let f := M.restricted m e hW
  have hk := (M.restricted_ker m e hZ hW ha).symm
  exact ⟨(quotientKerEquivOfSurjective (derivedProject M.D) (derivedProject_surjective M.D)).symm.trans
    ((quotientMulEquivOfEq hk).trans ((quotientKerEquivRange f).trans
      (MulEquiv.subgroupCongr (M.restricted_range m e hW))))⟩

include e hZ hW ha in
theorem target_generates :
    generatedUnits ((⁅J,J⁆ : Subgroup Lˣ) ⊔ Subgroup.center Lˣ) = ⊤ := by
  have ht := generatedUnits_eq_top (M.restricted_subnormal m e hW ha).2
    (Recovery.preimage_noncentral _ (M.restricted_nontrivial m e hZ hW))
  rw [restricted_range,Subgroup.comap_map_eq,project,ker_mk'] at ht
  exact ht


include e hW in
theorem no_finite_derived :
    NoFiniteQuotients ((⁅J,J⁆ : Subgroup Lˣ).map (project L)) := by
  rw [← M.restricted_range m e hW]
  intro F _ _ f x
  obtain ⟨y,rfl⟩ := (M.restricted m e hW).rangeRestrict_surjective x
  exact M.divisible.map_eq_one (f.comp (M.restricted m e hW).rangeRestrict) y

/-- All conclusions in the reduction to A with the original
hypotheses and no separate normality premise on the scalar groups. -/
theorem quotient_reduction (Z : Subgroup M.Dˣ) (J W : Subgroup Lˣ)
    (hz : Z ≤ Scalars k M.D) (hj : AlmostSubnormal J) (hw : W ≤ Subgroup.center Lˣ ⊓ J) :
    let _ := Subgroup.normal_of_le_center (hz.trans M.unit_center.ge)
    let _ := Subgroup.normal_of_le_center (hw.trans inf_le_left)
    (Factors.Quot (M.Hm m) Z ≃* Factors.Quot J W) →
      let P := (⁅J,J⁆ : Subgroup Lˣ).map (project L)
      ⁅M.Hm m,M.Hm m⁆ = M.N ∧
      Nonempty (Factors.Quot M.N Z ≃* (⁅J,J⁆ : Subgroup Lˣ).map (mk' W)) ∧
      NoFiniteQuotients P ∧ P.IsSubnormal ∧
      generatedUnits ((⁅J,J⁆ : Subgroup Lˣ) ⊔ Subgroup.center Lˣ) = ⊤ ∧
      (Subgroup.center (Factors.Quot (M.Hm m) Z)).map (ambient (M.Hm m) Z) =
        (Scalars k M.D).map (mk' Z) ∧
      (Subgroup.center (Factors.Quot J W)).map (ambient J W) =
        (Subgroup.center Lˣ ⊓ J).map (mk' W) ∧
      Nonempty (projectiveCommutator M.D ≃* P) := by
  let _ := Subgroup.normal_of_le_center (hz.trans M.unit_center.ge)
  have hc := hw.trans inf_le_left
  let _ := Subgroup.normal_of_le_center hc
  dsimp only
  intro d
  have hd := (M.restricted_subnormal m d hc hj).1
  rw [M.restricted_range] at hd
  exact ⟨M.derived_Hm m,M.derived_factor m d,M.no_finite_derived m d hc,hd,
    M.target_generates m d hz hc hj,M.level_center m hz,
    M.target_quotient_center m d hz hc hj,M.projected_derived m d hz hc hj⟩

end Model
end
end FreeCenter
