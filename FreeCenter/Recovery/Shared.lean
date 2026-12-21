module

public import FreeCenter.Recovery.Formula

/-! A single fractional-linear function for all five components in A
and the whole EC division ring in C, `prop:mobius`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Model

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] (M : Model.{u} k C)


open Recovery

variable {V L : Type*} [DivisionRing V] [Algebra k V] [DivisionRing L]

def IncludesFixed (P : Component k V M.N.subtype) : Prop :=
  ∀ x : M.Eˣ, M.L.σ x = (x : M.E) → ∃ a : Vˣ, M.eUnits x = P.j a

theorem includes_E : M.IncludesFixed M.componentE := fun x _ => ⟨x,rfl⟩
theorem includes_A : M.IncludesFixed M.componentA := fun x _ => ⟨umap M.fields.f x,rfl⟩
theorem includes_B : M.IncludesFixed M.componentB :=
  fun x _ => ⟨umap M.fields.g x,Subtype.ext (M.fields.Bunits_even _).symm⟩

theorem includes_moved {V : Type u} [DivisionRing V] [Algebra k V] {P : Component k V M.N.subtype} (h : M.IncludesFixed P) :
    M.IncludesFixed (M.moved P M.fields.u) := by
  intro x hx
  obtain ⟨a,ha⟩ := h x hx
  refine ⟨a,Subtype.ext ?_⟩
  change M.fields.inU x = (M.twist M.fields.u (P.j a)).val
  rw [← ha,M.twist_val]
  exact (M.fields.adjacent_fixed _ hx.symm).mul_inv_cancel.symm

theorem shared {P : Component k V M.N.subtype} (h : M.IncludesFixed P) :
    Common M.componentE P := by
  let i := Classical.arbitrary M.ι
  obtain ⟨a,ha⟩ := h (M.L.r i) (M.L.fixed_pair i).1
  obtain ⟨b,hb⟩ := h M.L.c M.L.sigma_c
  exact ⟨_,_,a,b,ha,hb,M.root.common i⟩

variable (Φ : projectiveCommutator M.D →* ProjectiveUnits L) (hi : Function.Injective Φ)
    (ha : AlmostSubnormal Φ.range)

/-- This stronger form also works for any further EC component of
the same universe containing the fixed units. -/
theorem mobius_all :
    ∃ m : Mobius k, ∀ {V : Type u} [DivisionRing V] [Algebra k V]
      (P : Component k V M.N.subtype), M.IncludesFixed P → MobiusLaw m ((M.setting Φ hi ha).lift P) := by
  obtain ⟨m,hm⟩ := (M.setting Φ hi ha).mobius M.componentE (model_determines M)
  exact ⟨m,fun P hp => (M.setting Φ hi ha).transport M.componentE P (M.shared hp) hm⟩

theorem mobius :
    let S := M.setting Φ hi ha
    ∃ m : Mobius k, MobiusLaw m (S.lift M.componentE) ∧
      MobiusLaw m (S.lift M.componentA) ∧ MobiusLaw m (S.lift M.componentB) ∧
      MobiusLaw m (S.lift (M.moved M.componentA M.fields.u)) ∧
      MobiusLaw m (S.lift (M.moved M.componentB M.fields.u)) := by
  obtain ⟨m,h⟩ := M.mobius_all Φ hi ha
  exact ⟨m,h _ M.includes_E,h _ M.includes_A,h _ M.includes_B,
    h _ (M.includes_moved M.includes_A),h _ (M.includes_moved M.includes_B)⟩

end Model

open Recovery

theorem EC.mobius {V L k : Type*} [Field k] [DivisionRing V] [Algebra k V] [DivisionRing L]
    (h : EC k V) {t : Vˣ} (ht : TransUnit k t)
    (Φ : ProjectiveUnits V →* ProjectiveUnits L) (hi : Function.Injective Φ)
    (ha : AlmostSubnormal Φ.range) :
    ∃ m : Mobius k, MobiusLaw m ((h.setting Φ hi ha).lift (h.component ht)) :=
  (h.setting Φ hi ha).mobius _ (self_determines h ht)

end
end FreeCenter
