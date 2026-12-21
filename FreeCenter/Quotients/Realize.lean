module

public import FreeCenter.Quotients.B

/-! Every admissible pair in `thm:B` actually defines an
isomorphism. The equation in the ambient quotient determines a
unique map between the subgroup quotients. -/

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

include hZ hW in
theorem realize_parameters (p : M.Parameters m W)
    (hz : Z.map (Orientation.theta p.1).toMonoidHom = W)
    (hJ : (M.Hm m).map (Orientation.theta p.1).toMonoidHom = J) :
    ∃! e : Factors.Quot (M.Hm m) Z ≃* Factors.Quot J W, M.Describes m e p := by
  let f := M.translated m W p.1 p.2
  have hc : Subgroup.center Lˣ ≤ J := (center_in_image p.1 m).trans hJ.le
  have hr (x : M.Hm m) : f x ∈ (ambient J W).range := by
    rw [ambient_range]
    apply mul_mem
    · exact ⟨_,hJ.le ⟨_,x.prop,rfl⟩,rfl⟩
    exact Subgroup.map_mono hc (show _ ∈ (Subgroup.center Lˣ).map (QuotientGroup.mk' W)
      from by rw [← ambient_range]; exact ⟨_,rfl⟩)
  have hk : (cls (M.Hm m) Z).ker ≤ f.ker := by
    intro x hx
    have hx' : x.val ∈ Z := (cls_one _ _ _).mp hx
    change M.translated m W p.1 p.2 x = 1
    rw [translated_central _ _ _ _ _ _ (M.unit_center.ge (hZ hx'))]
    exact (QuotientGroup.eq_one_iff _).mpr (hz.le ⟨_,hx',rfl⟩)
  obtain ⟨F,hF⟩ := factor _ (cls_surj _ _) f hk
  have hh (X) : F X ∈ (ambient J W).range := by
    obtain ⟨x,rfl⟩ := cls_surj _ _ X
    exact (DFunLike.congr_fun hF x).symm ▸ hr x
  choose ψ hψ using fun X => MonoidHom.mem_range.mp (hh X)
  have he : M.Describes m ψ p :=
    ⟨hz,hJ,fun x => (hψ _).trans (DFunLike.congr_fun hF x)⟩
  obtain ⟨e,he'⟩ := he.iso hW
  subst ψ
  refine ⟨e,he,fun u hu => ?_⟩
  apply MulEquiv.ext
  intro x
  obtain ⟨a,rfl⟩ := cls_surj _ _ x
  exact ambient_inj _ _ ((hu.apply a).trans (he.apply a).symm)

end Model
end
end FreeCenter
