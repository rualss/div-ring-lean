module

public import FreeCenter.Quotients.Realize

/-! Theorem B for isomorphisms of actual groups, and the index
assertions of `cor:B1`(a,c). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Factors

variable {G H : Type*} [Group G] [Group H]


def plain (J : Subgroup G) : Quot J ⊥ ≃* J :=
  (QuotientGroup.quotientMulEquivOfEq J.bot_subgroupOf).trans QuotientGroup.quotientBot

theorem plain_cls (J : Subgroup G) (x : J) : plain J (cls _ _ x) = x := rfl

theorem plain_out (J : Subgroup G) (x : J) :
    ambient J ⊥ ((plain J).symm x) = QuotientGroup.mk' ⊥ x.val := by
  rw [show (plain J).symm x = cls J ⊥ x from
    (plain J).symm_apply_eq.mpr (plain_cls J x).symm,ambient_apply]

def whole (Z : Subgroup G) [Z.Normal] : Quot ⊤ Z ≃* G ⧸ Z :=
  MulEquiv.ofBijective (ambient _ _) ⟨ambient_inj _ _,MonoidHom.range_eq_top.mp
    (by rw [ambient_range,Subgroup.map_top,MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)])⟩

end Factors

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C]

namespace Model

variable (M : Model.{u} k C) (m : ℕ)

open Factors

variable {L : Type w} [DivisionRing L] {J : Subgroup Lˣ}

theorem plain_iso (e : M.Hm m ≃* J) (ha : AlmostSubnormal J) :
    ∃ ψ : Orientation M.D L,
      (M.Hm m).map (Orientation.theta ψ).toMonoidHom = J ∧
      ∀ a : M.N, (e (M.includeN m a)).val = Orientation.theta ψ a.val := by
  let f := (plain (M.Hm m)).trans (e.trans (plain J).symm)
  obtain ⟨ψ,hψ⟩ := M.agree_exists m f bot_le bot_le ha
  refine ⟨ψ,hψ.image bot_le bot_le,fun x => ?_⟩
  have he := hψ x
  rw [M.raw_apply,show f _ = _ from MulEquiv.trans_apply ..,MulEquiv.trans_apply,
    plain_cls,plain_out] at he
  exact congrArg QuotientGroup.quotientBot he

theorem index_rigidity (e : M.Hm m ≃* J) (ha : AlmostSubnormal J) : m = J.index := by
  obtain ⟨ψ,hψ,_⟩ := M.plain_iso m e ha
  exact (M.Hm_index m).symm.trans (((M.Hm m).index_map_equiv (Orientation.theta ψ)).symm.trans
    (congrArg Subgroup.index hψ))

theorem levels_rigid (n : ℕ) (e : M.Hm m ≃* M.Hm n) : m = n :=
  (M.index_rigidity m e (AlmostSubnormal.normal _)).trans (M.Hm_index n)

theorem ambient_quotient {Z : Subgroup M.Dˣ} {W : Subgroup Lˣ}
    [Z.Normal] [W.Normal] (hz : Z ≤ Scalars k M.D) (hw : W ≤ Subgroup.center Lˣ)
    (e : Factors.Quot (M.Hm m) Z ≃* (Lˣ ⧸ W)) : m = 1 := by
  let f := e.trans (whole W).symm
  obtain ⟨p,hp⟩ := M.description m f hz hw le_top .top
  have he := hp.2.1
  exact (M.Hm_index m).symm.trans (((M.Hm m).index_map_equiv (Orientation.theta p.1)).symm.trans
    ((congrArg Subgroup.index he).trans Subgroup.index_top))

theorem no_quotient_iso (hm : m ≠ 1) (Z : Subgroup M.Dˣ) (W : Subgroup Lˣ)
    (hz : Z ≤ Scalars k M.D) (hw : W ≤ Subgroup.center Lˣ) :
    let _ := Subgroup.normal_of_le_center (hz.trans M.unit_center.ge)
    let _ := Subgroup.normal_of_le_center hw
    IsEmpty (Factors.Quot (M.Hm m) Z ≃* (Lˣ ⧸ W)) := by
  let _ := Subgroup.normal_of_le_center (hz.trans M.unit_center.ge)
  let _ := Subgroup.normal_of_le_center hw
  exact ⟨fun e => hm (M.ambient_quotient m hz hw e)⟩


theorem from_N (e : M.N ≃* commutator Lˣ) :
    ∃! ψ : Orientation M.D L, ∀ x : M.N, (e x).val = Orientation.theta ψ x.val := by
  let f := (MulEquiv.subgroupCongr M.Hm_zero).trans e
  obtain ⟨ψ,_,hψ⟩ := M.plain_iso 0 f (AlmostSubnormal.normal _)
  have he (x : M.N) : (e x).val = Orientation.theta ψ x.val := hψ x
  exact ⟨ψ,he,fun ρ hρ => Orientation.rigid M.N.subtype M.ring_generating M.witness
    fun a => (hρ a).symm.trans (he a)⟩

theorem from_G (e : M.Dˣ ≃* Lˣ) :
    ∃! ψ : Orientation M.D L, ∀ x : M.N, e x.val = Orientation.theta ψ x.val :=
  M.from_N (Graph.derived e)

theorem equivalences (L : Type w) [DivisionRing L] :
    (Nonempty (M.Dˣ ≃* Lˣ) ↔ Nonempty (ProjectiveUnits M.D ≃* ProjectiveUnits L)) ∧
    (Nonempty (ProjectiveUnits M.D ≃* ProjectiveUnits L) ↔
      Nonempty (M.N ≃* commutator Lˣ)) ∧
    (Nonempty (M.N ≃* commutator Lˣ) ↔
      Nonempty (L ≃+* M.D) ∨ Nonempty (L ≃+* M.Dᵐᵒᵖ)) := by
  have hp (e : ProjectiveUnits M.D ≃* ProjectiveUnits L) : Nonempty (Orientation M.D L) :=
    Orientation.nonempty_iff.mpr ((M.A1 L).mp ⟨Graph.derived e⟩)
  have hn (e : M.N ≃* commutator Lˣ) : Nonempty (Orientation M.D L) := by
    obtain ⟨ψ,_⟩ := (M.from_N e).exists
    exact ⟨ψ⟩
  rw [← Orientation.nonempty_iff]
  exact ⟨⟨fun ⟨e⟩ => ⟨projEquiv e⟩,fun ⟨e⟩ => (hp e).map Orientation.theta⟩,
    ⟨fun ⟨e⟩ => (hp e).map (fun ψ => Graph.derived (Orientation.theta ψ)),
      fun ⟨e⟩ => (hn e).map (fun ψ => projEquiv (Orientation.theta ψ))⟩,
    ⟨fun ⟨e⟩ => hn e,fun ⟨ψ⟩ => ⟨Graph.derived (Orientation.theta ψ)⟩⟩⟩

theorem projective_end (e : projectiveCommutator M.D →* projectiveCommutator M.D)
    (hi : Function.Injective e) (ha : AlmostSubnormal e.range) :
    Function.Surjective e := by
  let P := projectiveCommutator M.D
  have hc : ∀ H : Subgroup P, AlmostSubnormal H → AlmostSubnormal (H.map P.subtype) := by
    intro H h
    induction h with
    | top => rw [Subgroup.map_top,Subgroup.range_subtype]; exact AlmostSubnormal.normal _
    | step hl _ hlink ih =>
      refine .step (Subgroup.map_mono hl) ih ?_
      rw [← AlmostSubnormal.image_step _ hl]
      rcases hlink with hn|hn
      · exact Or.inl (hn.map _ (MonoidHom.subgroupMap_surjective _ _))
      exact Or.inr (Subgroup.FiniteIndex.map_of_surjective _ (MonoidHom.subgroupMap_surjective _ _))
  let p := P.subtype.comp e
  have hr : AlmostSubnormal p.range := by rw [show p = P.subtype.comp e from rfl,MonoidHom.range_comp]; exact hc _ ha
  have he := (M.theorem_A p (Subtype.val_injective.comp hi) hr).2
  intro x
  obtain ⟨a,ha⟩ := he.ge x.prop
  exact ⟨a,Subtype.ext ha⟩

end Model
end
end FreeCenter
