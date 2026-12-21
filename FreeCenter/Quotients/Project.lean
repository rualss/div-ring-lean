module

public import FreeCenter.Quotients.Factors
public import FreeCenter.Quotients.Transfer
public import FreeCenter.Quotients.Levels

/-! The induced image of N, before applying A in the proof of
`thm:B`. Its subnormality gives precisely the scalar center of
the target central quotient. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open Multiplicative

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C]



namespace Model

variable (M : Model.{u} k C) (m : ℕ)

open Factors

variable {L : Type w} [DivisionRing L] {J W : Subgroup Lˣ} {Z : Subgroup M.Dˣ}
    [Z.Normal] [W.Normal] (e : Factors.Quot (M.Hm m) Z ≃* Factors.Quot J W)
    (hZ : Z ≤ Scalars k M.D) (hW : W ≤ Subgroup.center Lˣ) (hj : W ≤ J)
    (ha : AlmostSubnormal J)

def raw : M.Hm m →* Lˣ ⧸ W :=
  (ambient J W).comp (e.toMonoidHom.comp (cls _ Z))

def projected : M.Hm m →* ProjectiveUnits L := (forget W hW).comp (M.raw m e)

def restricted : M.N →* ProjectiveUnits L := (M.projected m e hW).comp (M.includeN m)

theorem raw_apply (x : M.Hm m) : M.raw m e x = ambient J W (e (cls _ Z x)) := rfl
theorem raw_range : (M.raw m e).range = J.map (QuotientGroup.mk' W) := by
  rw [raw,MonoidHom.range_comp,MonoidHom.range_eq_top.mpr (e.surjective.comp (cls_surj _ _)),
    Subgroup.map_top,ambient_range]

theorem raw_ker (x : M.Hm m) : M.raw m e x = 1 ↔ x.val ∈ Z := by
  rw [raw_apply,map_eq_one_iff _ (ambient_inj J W),map_eq_one_iff _ e.injective,cls_one]

theorem projected_range : (M.projected m e hW).range = J.map (project L) := by
  rw [projected,MonoidHom.range_comp,raw_range,Subgroup.map_map]
  rfl

theorem restricted_range :
    (M.restricted m e hW).range = (⁅J,J⁆ : Subgroup Lˣ).map (project L) := by
  rw [restricted,MonoidHom.range_comp,← comm_Hm,map_commutator_eq,projected_range,
    Subgroup.map_commutator]

include ha in
theorem restricted_almost : AlmostSubnormal (M.restricted m e hW).range := by
  rw [restricted_range]
  exact ha.derived.image (project_central L).onto

include hZ in
theorem restricted_scalar {x : M.N} (hx : M.restricted m e hW x = 1) :
    x.val ∈ Subgroup.center M.Dˣ := by
  have hc : e (cls _ Z (M.includeN m x)) ∈ Subgroup.center (Factors.Quot J W) :=
    central_ambient (central_forget W hW (MonoidHom.mem_ker.mpr hx))
  have hz : Z ≤ Subgroup.center M.Dˣ := hZ.trans M.unit_center.ge
  have hd : Subgroup.centralizer ((⁅M.Hm m,M.Hm m⁆ : Subgroup M.Dˣ) : Set M.Dˣ) =
      Subgroup.center M.Dˣ := by rw [derived_Hm]; exact M.centralizer_N
  exact (center_iff hz hd (M.includeN m x)).mp ((center_equiv e _).mp hc)

include hZ in
theorem restricted_nontrivial : ∃ x, M.restricted m e hW x ≠ 1 := by
  refine ⟨M.Y,fun h => ?_⟩
  have := M.perfect
  have := M.nontrivial_N
  have hh := M.restricted_scalar m e hZ hW h
  apply M.normally_Y.noncentral (MonoidHom.id _) Function.surjective_id
  exact Subgroup.mem_center_iff.mpr fun x => Subtype.ext (Subgroup.mem_center_iff.mp hh x.val)

include ha in
theorem restricted_subnormal :
    (M.restricted m e hW).range.IsSubnormal ∧
      ((M.restricted m e hW).range.comap (project L)).IsSubnormal :=
  M.divisible.subnormal_range_and_comap _ (M.restricted_almost m e hW ha) (project L)

include e hZ hW ha in
theorem target_centralizer :
    Subgroup.centralizer ((⁅J,J⁆ : Subgroup Lˣ) : Set Lˣ) = Subgroup.center Lˣ := by
  have he := centralizer_subnormal (M.restricted_subnormal m e hW ha).2
    (Recovery.preimage_noncentral _ (M.restricted_nontrivial m e hZ hW))
  rw [M.restricted_range] at he
  refine le_antisymm ?_ (Subgroup.center_le_centralizer _)
  intro x hx
  apply he.le
  apply Subgroup.mem_centralizer_iff.mpr
  rintro a ⟨b,hb,hab⟩
  have hc := CentralKernel.conjugation (project_central L).central hab
  have hv : MulAut.conj b x = x := by
    rw [MulAut.conj_apply,Subgroup.mem_centralizer_iff.mp hx b hb,mul_inv_cancel_right]
  rwa [hc,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hv

include hZ ha in
theorem restricted_ker : (M.restricted m e hW).ker = (derivedProject M.D).ker := by
  ext1 x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,derivedProject_one]
  refine ⟨M.restricted_scalar m e hZ hW,fun hx => ?_⟩
  change forget W hW (ambient J W (e (cls _ Z (M.includeN m x)))) = 1
  apply (induced_kernel hW (M.target_centralizer m e hZ hW ha) _).mp
  exact (center_equiv e _).mpr (cls_center hx)

end Model
end
end FreeCenter
