module

public import FreeCenter.Quotients.Plain
public import FreeCenter.Quotients.Signed

/-! The two canonical restrictions of signed automorphisms in
`cor:B1`(d), to N and P(D). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open MulOpposite

variable {D L : Type*} [DivisionRing D] [DivisionRing L]


def onDerived (D : Type*) [DivisionRing D] :
    signedAut D →* MulAut (commutator Dˣ) where
  toFun a := Graph.derived a.val
  map_one' := MulEquiv.ext (fun _ => Subtype.ext rfl)
  map_mul' _ _ := MulEquiv.ext (fun _ => Subtype.ext rfl)

theorem onDerived_apply (a : signedAut D) (x : commutator Dˣ) :
    (onDerived D a x).val = a.val x.val := rfl

def onProjective (D : Type*) [DivisionRing D] :
    signedAut D →* MulAut (projectiveCommutator D) where
  toFun a := Graph.derived (projEquiv a.val)
  map_one' := by
    apply MulEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := derivedProject_surjective D x
    exact Subtype.ext rfl
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := derivedProject_surjective D x
    exact Subtype.ext rfl

theorem onProjective_apply (a : signedAut D) (x : commutator Dˣ) :
    (onProjective D a (derivedProject D x)).val = project D (a.val x.val) := rfl

namespace Model

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] (M : Model.{u} k C)

theorem signed_ext {f g : signedAut M.D} (h : ∀ x : M.N, f.val x.val = g.val x.val) : f = g := by
  obtain ⟨p,rfl⟩ := M.signed_bijective.surjective f
  obtain ⟨q,rfl⟩ := M.signed_bijective.surjective g
  exact congrArg signed (Orientation.rigid M.N.subtype M.ring_generating M.witness h)

theorem derived_bijective : Function.Bijective (onDerived M.D) := by
  constructor
  · intro a b he
    exact M.signed_ext (fun x => congrArg Subtype.val (DFunLike.congr_fun he x))
  intro e
  obtain ⟨ψ,hψ⟩ := (M.from_N e).exists
  exact ⟨signed ψ,MulEquiv.ext fun a => Subtype.ext (hψ a).symm⟩

theorem projective_bijective : Function.Bijective (onProjective M.D) := by
  constructor
  · intro f g he
    obtain ⟨a,rfl⟩ := M.signed_bijective.surjective f
    obtain ⟨b,rfl⟩ := M.signed_bijective.surjective g
    have := M.perfect
    exact congrArg signed (Orientation.rigid_projective M.N.subtype M.ring_generating M.witness
      (fun x => congrArg Subtype.val (DFunLike.congr_fun he (derivedProject M.D x))))
  intro e
  let P := projectiveCommutator M.D
  let f := P.subtype.comp e.toMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hp : AlmostSubnormal f.range := by
    unfold f
    rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr e.surjective,Subgroup.map_top,
      Subgroup.range_subtype]
    exact .normal _
  obtain ⟨ψ,hψ⟩ := (M.reconstruct f hf hp).exists
  refine ⟨signed ψ,MulEquiv.ext (fun x => ?_)⟩
  obtain ⟨a,rfl⟩ := derivedProject_surjective M.D x
  exact Subtype.ext (hψ a).symm

def derived_aut : signedAut M.D ≃* MulAut M.N :=
  MulEquiv.ofBijective _ M.derived_bijective

def projective_aut : signedAut M.D ≃* MulAut (projectiveCommutator M.D) :=
  MulEquiv.ofBijective _ M.projective_bijective

def projective_derived_aut : MulAut (projectiveCommutator M.D) ≃* MulAut M.N :=
  M.projective_aut.symm.trans M.derived_aut

end Model
end
end FreeCenter
