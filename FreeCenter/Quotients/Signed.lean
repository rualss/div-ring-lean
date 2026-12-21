module

public import FreeCenter.Quotients.Realize

/-! The automorphisms and antiautomorphisms, realized through θ
as a subgroup of automorphisms of the unit group. For the constructed
D the representation is faithful including orientation. See
`cor:B1`(d). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open MulOpposite

variable {D L : Type*} [DivisionRing D] [DivisionRing L]


namespace Orientation

def compose : Orientation D D → Orientation D D → Orientation D D
  | .inl f,.inl g => .inl (g.trans f)
  | .inl f,.inr g => .inr (g.trans (RingEquiv.op f))
  | .inr f,.inl g => .inr (g.trans f)
  | .inr f,.inr g => .inl ((g.trans (RingEquiv.op f)).trans (RingEquiv.opOp D).symm)

theorem theta_compose (f g : Orientation D D) :
    theta (compose f g) = (theta f : MulAut Dˣ) * theta g := by
  apply MulEquiv.ext
  intro x
  rw [MulAut.mul_apply]
  apply Units.ext
  cases f <;> cases g <;> simp [compose,direct,reverse]

def inverse : Orientation D D → Orientation D D
  | .inl f => .inl f.symm
  | .inr f => .inr ((RingEquiv.opOp D).trans (RingEquiv.op f.symm))

theorem theta_inverse (f : Orientation D D) : theta (inverse f) = (theta f : MulAut Dˣ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply MulEquiv.ext
  intro x
  rw [MulAut.mul_apply,MulAut.one_apply]
  apply Units.ext
  cases f <;> simp [inverse,reverse,direct]

end Orientation

/-- Aut±(D) with its specified action on units. -/
def signedAut (D : Type*) [DivisionRing D] : Subgroup (MulAut Dˣ) where
  carrier := Set.range (Orientation.theta (D := D) (L := D))
  one_mem' := ⟨.inl (RingEquiv.refl D),MulEquiv.ext (fun _ => Units.ext rfl)⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨_,f.theta_compose g⟩
  inv_mem' := by
    rintro _ ⟨f,rfl⟩
    exact ⟨_,f.theta_inverse⟩

def signed (f : Orientation D D) : signedAut D := ⟨f.theta,f,rfl⟩

theorem Model.signed_bijective {k C : Type*} [Field k] [DivisionRing C] [Algebra k C]
    (M : Model.{u} k C) : Function.Bijective (signed (D := M.D)) := by
  constructor
  · intro f g h
    exact Orientation.rigid M.N.subtype M.ring_generating M.witness
      fun x => DFunLike.congr_fun (congrArg Subtype.val h) _
  rintro ⟨a,f,rfl⟩
  exact ⟨f,rfl⟩

end
end FreeCenter
