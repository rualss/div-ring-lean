module

public import FreeCenter.Quotients.Semidirect

/-! The two-element center in `rem:L1764`. We also allow the
finite-index target to be in another division ring. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Model

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] (M : Model.{u} k C)


variable {L : Type w} [DivisionRing L] (h : Nat.card k = 2)

theorem no_unit_group (L : Type*) [DivisionRing L] : IsEmpty (M.N ≃* Lˣ) := by
  constructor
  intro e
  let f := (MulEquiv.subgroupCongr M.Hm_zero).trans (e.trans Subgroup.topEquiv.symm)
  exact zero_ne_one ((M.index_rigidity 0 f .top).trans Subgroup.index_top)

include h

theorem trivial_scalar : Scalars k M.D = ⊥ := by
  have : Subsingleton kˣ := (Nat.card_eq_one_iff_unique.mp ((Nat.card_units k).trans
    (by rw [h]))).1
  rw [FreeCenter.scalar_range]
  apply bot_unique
  rintro _ ⟨x,rfl⟩
  rw [Subsingleton.elim x 1,map_one]
  exact one_mem _

theorem trivial_center : Subgroup.center M.Dˣ = ⊥ := M.unit_center.trans (M.trivial_scalar h)

theorem projective_identification : Function.Bijective (derivedProject M.D) := by
  refine ⟨(injective_iff_map_eq_one _).mpr ?_,derivedProject_surjective _⟩
  intro x hx
  rw [derivedProject_one,M.trivial_center h,Subgroup.mem_bot] at hx
  exact Subtype.ext hx

theorem projective_determines (L : Type*) [DivisionRing L] :
    Nonempty (M.N ≃* projectiveCommutator L) ↔
      Nonempty (L ≃+* M.D) ∨ Nonempty (L ≃+* M.Dᵐᵒᵖ) := by
  let f := MulEquiv.ofBijective _ (M.projective_identification h)
  rw [← M.A1 L]
  exact ⟨fun ⟨g⟩ => ⟨f.symm.trans g⟩,fun ⟨g⟩ => ⟨f.trans g⟩⟩

theorem target_trivial (e : M.Dˣ ≃* Lˣ) (z : Lˣ) (hz : z ∈ Subgroup.center Lˣ) : z = 1 := by
  obtain ⟨a,rfl⟩ := e.surjective z
  rw [center_equiv,M.trivial_center h,Subgroup.mem_bot] at hz
  rw [hz,map_one]

theorem extend_unique {f g : M.Dˣ ≃* Lˣ} (he : ∀ a : M.N, f a.val = g a.val) : f = g := by
  let a : MulAut M.Dˣ := f.trans g.symm
  have hf : a ∈ M.fixedN := by
    apply (M.fix_iff a).mpr
    exact fun x => (g.symm_apply_eq).mpr (he x)
  obtain ⟨c,hc⟩ := M.fixed_twist hf
  have hh : M.scalar c = 1 := Subgroup.mem_bot.mp ((M.trivial_center h).le (M.scalar_central c))
  apply MulEquiv.ext
  intro x
  have hx : a x = x := by rw [← hc,M.centralTwist_apply,hh,one_zpow,mul_one]
  exact g.symm_apply_eq.mp hx

theorem extend_Hm (m : ℕ) {J : Subgroup Lˣ} (ha : AlmostSubnormal J) (e : M.Hm m ≃* J) :
    ∃! f : M.Dˣ ≃* Lˣ, ∀ x : M.Hm m, f x.val = (e x).val := by
  let q := (Factors.plain (M.Hm m)).trans (e.trans (Factors.plain J).symm)
  obtain ⟨⟨ψ,ω⟩,_,_,he⟩ := M.description m q bot_le bot_le bot_le ha
  have hh (x : M.Hm m) : Orientation.theta ψ x.val = (e x).val := by
    specialize he x
    obtain ⟨a,ha⟩ := Factors.cls_surj _ _ (ω (M.degreeMap m x))
    have ha' : a = 1 := Subtype.ext (M.target_trivial h (Orientation.theta ψ) _ a.prop)
    have hw : ω (M.degreeMap m x) = 1 := ha.symm.trans (by rw [ha',map_one])
    change Factors.ambient J ⊥ ((Factors.plain J).symm
      (e (Factors.plain _ (Factors.cls _ _ x)))) =
      QuotientGroup.mk' ⊥ (Orientation.theta ψ x.val) * Factors.scalarsIn ⊥ (ω _) at he
    rw [Factors.plain_cls,Factors.plain_out,hw,map_one,mul_one] at he
    exact congrArg QuotientGroup.quotientBot he.symm
  exact ⟨_,hh,fun f hf => M.extend_unique h
    (fun x => (hf (M.includeN m x)).trans (hh _).symm)⟩

theorem extend_finite_index {H : Subgroup M.Dˣ} {J : Subgroup Lˣ}
    [H.FiniteIndex] [J.FiniteIndex] (e : H ≃* J) :
    ∃! f : M.Dˣ ≃* Lˣ, ∀ x : H, f x.val = (e x).val := by
  obtain ⟨m,_,rfl⟩ := (M.finite_index H).mp inferInstance
  have hJ : AlmostSubnormal J := .step le_top .top (.inr (by
    unfold Subgroup.subgroupOf
    infer_instance))
  exact M.extend_Hm h _ hJ e

end Model
end
end FreeCenter
