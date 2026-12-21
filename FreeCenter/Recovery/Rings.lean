module

public import FreeCenter.Recovery.Additive

/-! One orientation for all components in A, and the corresponding
choice in C. See `prop:additive`, `prop:glue`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Model

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] (M : Model.{u} k C)


open Recovery

variable {V L : Type*} [DivisionRing V] [Algebra k V] [DivisionRing L]
    (Φ : projectiveCommutator M.D →* ProjectiveUnits L) (hi : Function.Injective Φ)
    (ha : AlmostSubnormal Φ.range)

theorem additive :
    let S := M.setting Φ hi ha
    (∀ {V : Type u} [DivisionRing V] [Algebra k V] (P : Component k V M.N.subtype),
      M.IncludesFixed P → ExtendsToRing (S.lift P)) ∨
    (∀ {V : Type u} [DivisionRing V] [Algebra k V] (P : Component k V M.N.subtype),
      M.IncludesFixed P → ExtendsToRing (invertLift (S.lift P))) := by
  let S := M.setting Φ hi ha
  obtain ⟨m,hm⟩ := M.mobius_all Φ hi ha
  have ht : TransUnit k M.L.c := M.L.c_trans
  rcases (hm _ M.includes_E).cases (S.lift_scalar M.componentE) ht with h | h
  · left
    intro V _ _ P hP
    obtain ⟨x,hx⟩ := P.trans
    have hs : ScalarTest k (S.lift P) := S.lift_scalar P
    exact ((hm _ hP).direct hs h.1 h.2).extends_to_ring P.ec hs hx
  right
  intro V _ _ P hP
  obtain ⟨x,hx⟩ := P.trans
  have hs : ScalarTest k (S.lift P) := S.lift_scalar P
  exact ((hm _ hP).reverse hs h.1 h.2).extends_to_ring P.ec hs.invert hx

def RingLifts (p : M.N →* ProjectiveUnits L) : Prop :=
  ∀ {V : Type u} [DivisionRing V] [Algebra k V] (P : Component k V M.N.subtype),
    M.IncludesFixed P → ∃ f : V →+* L, ∀ x : Vˣ,
      project L (Units.map f.toMonoidHom x) = p (P.j x)

include hi ha in
theorem ring_lifts :
    M.RingLifts (Φ.comp (derivedProject M.D)) ∨
    M.RingLifts ((projEquiv (invOp L)).toMonoidHom.comp (Φ.comp (derivedProject M.D))) := by
  let S := M.setting Φ hi ha
  rcases M.additive Φ hi ha with h|h
  · left
    intro V _ _ P hP
    obtain ⟨f,_,_,hf⟩ := h P hP
    exact ⟨f,fun x => (congrArg (project L) (show Units.map f.toMonoidHom x = S.lift P x from
      Units.ext (hf x))).trans (S.project_lift P x)⟩
  right
  intro V _ _ P hP
  obtain ⟨f,_,_,hf⟩ := h P hP
  refine ⟨f,fun x => ?_⟩
  have he : Units.map f.toMonoidHom x = invOp L (S.lift P x) := Units.ext (hf x)
  rw [he,← projEquiv_apply]
  exact congrArg (projEquiv (invOp L)) (S.project_lift P x)

end Model

open Recovery

theorem EC.additive {V L k : Type*} [Field k] [DivisionRing V] [Algebra k V] [DivisionRing L]
    (h : EC k V) {t : Vˣ} (ht : TransUnit k t)
    (Φ : ProjectiveUnits V →* ProjectiveUnits L) (hi : Function.Injective Φ)
    (ha : AlmostSubnormal Φ.range) :
    let φ := (h.setting Φ hi ha).lift (h.component ht)
    ExtendsToRing φ ∨ ExtendsToRing (invertLift φ) := by
  let S := h.setting Φ hi ha
  obtain ⟨m,hm⟩ := h.mobius ht Φ hi ha
  have hs : ScalarTest k (S.lift (h.component ht)) := S.lift_scalar _
  rcases hm.cases hs ht with he|he
  · exact Or.inl ((hm.direct hs he.1 he.2).extends_to_ring h hs ht)
  exact Or.inr ((hm.reverse hs he.1 he.2).extends_to_ring h hs.invert ht)

end
end FreeCenter
