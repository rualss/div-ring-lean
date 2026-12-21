module

public import FreeCenter.Recovery.A

/-! Central quotients of subgroups and their faithful inclusion
into the corresponding ambient quotient, `thm:B`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Factors

variable {G H : Type*} [Group G] [Group H]



open QuotientGroup

variable (J Z : Subgroup G) [Z.Normal]

/-- If Z ≤ J this is J/Z, with the denominator represented as
a subgroup of the domain. -/
abbrev Quot := J ⧸ Z.subgroupOf J
abbrev cls : J →* Quot J Z := mk' _
abbrev scalar (Z : Subgroup G) [Z.Normal] := Quot (Subgroup.center G) Z

def ambient : Quot J Z →* G ⧸ Z := QuotientGroup.map _ _ J.subtype le_rfl

theorem ambient_apply (x : J) : ambient J Z (cls J Z x) = mk' Z x.val := rfl
theorem cls_surj : Function.Surjective (cls J Z) := mk'_surjective _

theorem cls_one (x : J) : cls J Z x = 1 ↔ x.val ∈ Z := eq_one_iff _

theorem ambient_inj : Function.Injective (ambient J Z) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := cls_surj _ _ x
  exact (cls_one J Z y).mpr ((eq_one_iff _).mp hx)

theorem ambient_range : (ambient J Z).range = J.map (mk' Z) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := cls_surj _ _ x
    exact ⟨a,a.prop,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨cls J Z ⟨x,hx⟩,rfl⟩

theorem ambient_mem (h : Z ≤ J) (x : G) : mk' Z x ∈ (ambient J Z).range ↔ x ∈ J := by
  have he : J.comap (MonoidHom.id _) = J := rfl
  rw [ambient_range]
  change x ∈ (J.map (mk' Z)).comap (mk' Z) ↔ _
  rw [Subgroup.comap_map_eq_self (by rw [ker_mk']; exact h)]

abbrev scalarsIn : scalar Z →* G ⧸ Z := ambient _ Z

theorem scalar_center (x : scalar Z) : scalarsIn Z x ∈ Subgroup.center (G ⧸ Z) := by
  obtain ⟨a,rfl⟩ := cls_surj _ _ x
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨b,rfl⟩ := mk'_surjective Z y
  change mk' Z b * mk' Z a.val = mk' Z a.val * mk' Z b
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp a.prop]

theorem quotient_central (hz : Z ≤ Subgroup.center G) : CentralExtension (mk' Z) :=
  ⟨mk'_surjective _,by rwa [ker_mk']⟩

def forget (hz : Z ≤ Subgroup.center G) : G ⧸ Z →* G ⧸ Subgroup.center G :=
  QuotientGroup.map _ _ (MonoidHom.id _) hz

theorem forget_mk (hz : Z ≤ Subgroup.center G) (x : G) :
    forget Z hz (mk' Z x) = mk' (Subgroup.center G) x := rfl

theorem forget_cls (hz : Z ≤ Subgroup.center G) (x : J) :
    forget Z hz (ambient J Z (cls J Z x)) = mk' (Subgroup.center G) x.val := rfl

theorem ker_forget (hz : Z ≤ Subgroup.center G) :
    (forget Z hz).ker = (scalarsIn Z).range := by
  ext1 a
  obtain ⟨x,rfl⟩ := mk'_surjective Z a
  rw [MonoidHom.mem_ker,forget_mk,ambient_mem _ _ hz]
  exact eq_one_iff x

theorem central_forget (hz : Z ≤ Subgroup.center G) :
    (forget Z hz).ker ≤ Subgroup.center (G ⧸ Z) := by
  rw [ker_forget]
  rintro _ ⟨x,rfl⟩
  exact scalar_center _ x

variable {J Z}

theorem factor {A : Type*} [Group A] (f : A →* G) (hf : Function.Surjective f)
    (g : A →* H) (h : f.ker ≤ g.ker) :
    ∃ F : G →* H, F.comp f = g := by
  let e := MonoidHom.liftOfSurjective (G₃ := H) f hf
  exact ⟨e ⟨g,h⟩,congrArg Subtype.val (e.symm_apply_apply ⟨g,h⟩)⟩

theorem factor_injective {A : Type*} [Group A] (f : A →* G) (hf : Function.Surjective f)
    (g : A →* H) (h : f.ker = g.ker) :
    ∃ F : G →* H, F.comp f = g ∧ Function.Injective F ∧ F.range = g.range := by
  obtain ⟨F,hF⟩ := factor f hf g h.le
  refine ⟨F,hF,?_,by rw [← hF,MonoidHom.range_comp,MonoidHom.range_eq_top.mpr hf,Subgroup.map_top]⟩
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := hf x
  exact MonoidHom.mem_ker.mp (h.ge (MonoidHom.mem_ker.mpr ((DFunLike.congr_fun hF a).symm.trans hx)))


theorem central_ambient {x : Quot J Z}
    (h : ambient J Z x ∈ Subgroup.center (G ⧸ Z)) : x ∈ Subgroup.center (Quot J Z) := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply ambient_inj
  rw [map_mul,map_mul,Subgroup.mem_center_iff.mp h]

theorem central_derived (hZ : Z ≤ Subgroup.center G) {x : J}
    (h : cls J Z x ∈ Subgroup.center (Quot J Z)) :
    x.val ∈ Subgroup.centralizer ((⁅J,J⁆ : Subgroup G) : Set G) := by
  have he (a : G) (ha : a ∈ J) : Commute (mk' Z x.val) (mk' Z a) :=
    ((show Commute (cls J Z x) (cls J Z ⟨a,ha⟩) from
      (Subgroup.mem_center_iff.mp h _).symm).map (ambient J Z))
  have hh : ⁅J,J⁆ ≤ Subgroup.centralizer ({x.val} : Set G) := by
    apply Subgroup.commutator_le.mpr
    intro a ha b hb
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (CentralKernel.comm_lift (quotient_central Z hZ).central (he _ ha) (he _ hb)).symm
  exact Subgroup.mem_centralizer_iff.mpr (fun _ ha =>
    (Subgroup.mem_centralizer_singleton_iff.mp (hh ha)).eq)

theorem cls_center {x : J} (h : x.val ∈ Subgroup.center G) :
    cls J Z x ∈ Subgroup.center (Quot J Z) := by
  apply central_ambient
  rw [ambient_apply]
  exact scalar_center Z (cls _ Z ⟨_,h⟩)

theorem center_iff (hZ : Z ≤ Subgroup.center G)
    (hc : Subgroup.centralizer ((⁅J,J⁆ : Subgroup G) : Set G) = Subgroup.center G) (x : J) :
    cls J Z x ∈ Subgroup.center (Quot J Z) ↔ x.val ∈ Subgroup.center G :=
  ⟨fun h => hc.le (central_derived hZ h),cls_center⟩

theorem scalar_iff (hZ : Z ≤ Subgroup.center G) {x : J} :
    forget Z hZ (ambient J Z (cls J Z x)) = 1 ↔ x.val ∈ Subgroup.center G :=
  eq_one_iff _

theorem induced_kernel (hZ : Z ≤ Subgroup.center G)
    (hc : Subgroup.centralizer ((⁅J,J⁆ : Subgroup G) : Set G) = Subgroup.center G)
    (x : Quot J Z) :
    x ∈ Subgroup.center (Quot J Z) ↔ forget Z hZ (ambient J Z x) = 1 := by
  obtain ⟨a,rfl⟩ := cls_surj _ _ x
  exact (center_iff hZ hc a).trans (scalar_iff hZ).symm

end Factors
end
end FreeCenter
