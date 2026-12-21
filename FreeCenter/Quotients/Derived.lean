module

public import FreeCenter.Quotients.Project

/-! Apply Theorem A to the induced projective embedding in
`thm:B`. On N the central correction vanishes. -/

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

def Agrees (ψ : Orientation M.D L) := ∀ x : M.N,
  M.raw m e (M.includeN m x) = QuotientGroup.mk' W (Orientation.theta ψ x.val)

include hZ hW ha in
theorem agree_exists : ∃ ψ, M.Agrees m e ψ := by
  obtain ⟨p,hp,hi,hr⟩ := factor_injective _ (derivedProject_surjective M.D) _
    (M.restricted_ker m e hZ hW ha).symm
  have hn : AlmostSubnormal p.range := hr.symm ▸ M.restricted_almost m e hW ha
  obtain ⟨ψ,hψ⟩ := (M.reconstruct p hi hn).exists
  have := M.perfect
  let f := (M.raw m e).comp (M.includeN m)
  let g := (QuotientGroup.mk' W).comp ((Orientation.theta ψ).toMonoidHom.comp M.N.subtype)
  have he : f = g := by
    apply CentralKernel.lift_unique (central_forget W hW)
    intro x
    exact (DFunLike.congr_fun hp x).symm.trans (hψ x)
  exact ⟨ψ,fun x => DFunLike.congr_fun he x⟩

theorem agree_unique {ψ ρ : Orientation M.D L} (h : M.Agrees m e ψ) (h' : M.Agrees m e ρ)
    (hw : W ≤ Subgroup.center Lˣ) : ψ = ρ := by
  have := M.perfect
  exact Orientation.rigid_projective M.N.subtype M.ring_generating M.witness
    fun a => congrArg (forget W hw) ((h a).symm.trans (h' a))

variable {M m e}

theorem Agrees.ker {ψ : Orientation M.D L} (h : M.Agrees m e ψ) (x : M.N) :
    x.val ∈ Z ↔ Orientation.theta ψ x.val ∈ W := by
  rw [← M.includeN_val m x,← M.raw_ker m e,h x,M.includeN_val]
  exact QuotientGroup.eq_one_iff _

theorem Agrees.scalars {ψ : Orientation M.D L} (h : M.Agrees m e ψ)
    (hz : Z ≤ Scalars k M.D) (hw : W ≤ Subgroup.center Lˣ) :
    Z.map (Orientation.theta ψ).toMonoidHom = W := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (h.ker ⟨x,M.main.scalars (hz hx)⟩).mp hx
  intro y hy
  obtain ⟨x,rfl⟩ := (Orientation.theta ψ).surjective y
  have hx : x ∈ M.N := M.main.scalars (M.unit_center.le ((center_equiv _ _).mp (hw hy)))
  exact ⟨x,(h.ker ⟨x,hx⟩).mpr hy,rfl⟩

theorem Agrees.target_center {ψ : Orientation M.D L} (h : M.Agrees m e ψ)
    (hw : W ≤ J) : Subgroup.center Lˣ ≤ J := by
  intro y hy
  obtain ⟨x,rfl⟩ := (Orientation.theta ψ).surjective y
  have hx : x ∈ M.N := M.main.scalars (M.unit_center.le ((center_equiv _ _).mp hy))
  apply (ambient_mem J W hw _).mp
  rw [← show M.raw m e (M.includeN m ⟨x,hx⟩) = _ from h _]
  exact ⟨_,rfl⟩

end Model
end
end FreeCenter
