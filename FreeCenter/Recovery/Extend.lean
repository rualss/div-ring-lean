module

public import FreeCenter.Recovery.Rings
public import FreeCenter.Units.Periodic

/-! Agreement on E, the universal property of R and extension to
D. Both copies of R in `prop:glue` use the same argument. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

def unitMap {A B : Type*} [Ring A] [Ring B] (f : A →+* B) : Aˣ →* Bˣ :=
  Units.map f.toMonoidHom

theorem unitMap_val {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (x : Aˣ) :
    (unitMap f x : B) = f x := rfl

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


variable {L : Type*} [DivisionRing L]

def RingLift (p : T.Rˣ →* ProjectiveUnits L) (f : T.D →+* L) : Prop :=
  ∀ r, project L (unitMap f (T.inR r)) = p r

theorem assemble_lift (h : T.Rich) (p : T.Rˣ →* ProjectiveUnits L)
    (a : T.A →+* L) (b : T.B →+* L)
    (ha : ∀ x, project L (unitMap a x) = p (T.j₀ x))
    (hb : ∀ x, project L (unitMap b x) = p (T.j₁ x)) :
    ∃ f : T.D →+* L, T.RingLift p f := by
  have := h.ecE.perfect
  have he : (unitMap a).comp (umap T.f) = (unitMap b).comp (umap T.g) := by
    apply CentralKernel.lift_unique (project_central L).central
    intro x
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,ha,hb,j_left,j_right]
  have hc : ∀ x, a (T.f.toRingHom x) = b (T.g.toRingHom x) := by
    intro x
    by_cases hz : x = 0
    · simp [hz]
    exact congrArg Units.val (DFunLike.congr_fun he (Units.mk0 x hz))
  let r : T.R →+* L := Amalgam.lift a b hc
  have hr : (project L).comp (unitMap r) = p := by
    have hh : ((project L).comp (unitMap r)).eqLocus p = ⊤ := by
      apply T.generates_units
      · intro x
        have h₀ : unitMap r (T.j₀ x) = unitMap a x := Units.ext (Amalgam.lift_left a b hc x)
        change project L _ = _
        rw [h₀,ha]
      intro x
      have h₁ : unitMap r (T.j₁ x) = unitMap b x := Units.ext (Amalgam.lift_right a b hc x)
      change project L _ = _
      rw [h₁,hb]
    exact MonoidHom.ext fun x => (show x ∈ ((project L).comp (unitMap r)).eqLocus p from
      hh.symm ▸ Subgroup.mem_top x)
  have := T.simple_ring h.diff
  let _ := T.alt.oreSet
  obtain ⟨f,hf,_⟩ := Ore.extend T.fractions r r.injective
  refine ⟨f,fun x => ?_⟩
  have he' : unitMap f (T.inR x) = unitMap r x := Units.ext (DFunLike.congr_fun hf (x : T.R))
  rw [he']
  exact DFunLike.congr_fun hr x

end Twins

namespace Model

variable {k C L : Type*} [Field k] [DivisionRing C] [Algebra k C] [DivisionRing L]
    (M : Model.{u} k C) {p : M.N →* ProjectiveUnits L}

theorem two_amalgams (h : M.RingLifts p) :
    ∃ f g : M.D →+* L, M.fields.RingLift (p.comp M.ringN) f ∧
      M.fields.RingLift ((p.comp (M.twist M.fields.u)).comp M.ringN) g := by
  obtain ⟨a,ha⟩ := h _ M.includes_A
  obtain ⟨b,hb⟩ := h _ M.includes_B
  obtain ⟨f,hf⟩ := M.fields.assemble_lift M.L.rich (p.comp M.ringN) a b ha hb
  obtain ⟨a',ha'⟩ := h _ (M.includes_moved M.includes_A)
  obtain ⟨b',hb'⟩ := h _ (M.includes_moved M.includes_B)
  obtain ⟨g,hg⟩ := M.fields.assemble_lift M.L.rich
    ((p.comp (M.twist M.fields.u)).comp M.ringN) a' b' ha' hb'
  exact ⟨f,g,hf,hg⟩

end Model
end
end FreeCenter
