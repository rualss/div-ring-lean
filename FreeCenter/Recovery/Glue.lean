module

public import FreeCenter.Recovery.Rigidity

/-! The two lifted amalgams glue on all of N, `prop:glue`.
The conclusion records the formula on the original projective
homomorphism in each orientation. -/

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

theorem by_rings (H : Subgroup M.N)
    (h₀ : ∀ r, M.ringN r ∈ H) (h₁ : ∀ r, M.twist M.fields.u (M.ringN r) ∈ H) :
    H = ⊤ := by
  have he : M.N ≤ H.map M.N.subtype := by
    refine le_trans (show M.N = _ from
      (M.fields.kernel M.L.rich).symm.trans (M.fields.ker_two M.L.rich)).le ?_
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨r,rfl⟩|⟨r,rfl⟩)
    · exact ⟨_,h₀ r,rfl⟩
    exact ⟨_,h₁ r,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,hy'⟩ := he x.prop
  exact (M.N.subtype_injective (show M.N.subtype y = M.N.subtype x from hy')) ▸ hy

theorem on_overlap {p : M.N →* ProjectiveUnits L} {f g : M.D →+* L}
    (hf : M.fields.RingLift (p.comp M.ringN) f)
    (hg : ∀ r, project L (unitMap g (M.fields.uR r)) =
      p (M.twist M.fields.u (M.ringN r))) : f = g := by
  have hc : ringCenter M.D ≤ M.fields.Q := by
    rw [M.main.central]
    rintro _ ⟨a,rfl⟩
    exact M.fields.inE.commutes a ▸ M.fields.coeff_mem (algebraMap k M.E a)
  apply Twins.shared_ext hc
  rintro _ ⟨⟨_,⟨r,rfl⟩,rfl⟩,⟨_,⟨s,rfl⟩,hs⟩⟩
  have he : M.fields.inR r = M.fields.uR s := by
    change _ = MulAut.conj M.fields.u (M.fields.inR s)
    have he : M.fields.inR s = MulAut.conj M.fields.u⁻¹ (M.fields.inR r) := Units.ext hs
    rw [he,← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply]
  apply Proportional.of_project
  rw [hf,he,hg,MonoidHom.comp_apply]
  exact congrArg p (Subtype.ext he)

theorem glue_direct {p : M.N →* ProjectiveUnits L} (h : M.RingLifts p) :
    ∃ f : M.D →+* L, ∀ x : M.N, p x = project L (unitMap f x.val) := by
  obtain ⟨f,g',hf,hg'⟩ := M.two_amalgams h
  let g := g'.comp (ad M.fields.u⁻¹).toRingHom
  have hg (r) : project L (unitMap g (M.fields.uR r)) =
      p (M.twist M.fields.u (M.ringN r)) := by
    have he : unitMap g (M.fields.uR r) = unitMap g' (M.fields.inR r) := by
      apply Units.ext
      change g' (ad M.fields.u⁻¹ (ad M.fields.u _)) = _
      rw [← ad_mul,inv_mul_cancel,ad_one]
      rfl
    rw [he]
    exact hg' r
  have he := M.on_overlap hf hg
  rw [← he] at hg
  let q := (project L).comp ((unitMap f).comp M.N.subtype)
  have hh : p.eqLocus q = ⊤ := M.by_rings _ (fun r => (hf r).symm) (fun r => (hg r).symm)
  exact ⟨f,fun x => (show x ∈ p.eqLocus q from hh.symm ▸ Subgroup.mem_top x)⟩

include hi ha in
theorem glue :
    (∃ f : M.D →+* L, Function.Injective f ∧ ∀ x : M.N,
      Φ (derivedProject M.D x) = project L (unitMap f x.val)) ∨
    (∃ f : M.D →+* Lᵐᵒᵖ, Function.Injective f ∧ ∀ x : M.N,
      Φ (derivedProject M.D x) = project L ((invOp L).symm (unitMap f x.val))) := by
  rcases M.ring_lifts Φ hi ha with h | h
  · obtain ⟨f,hf⟩ := M.glue_direct h
    exact .inl ⟨f,f.injective,hf⟩
  obtain ⟨f,hf⟩ := M.glue_direct h
  right
  refine ⟨f,f.injective,fun x => (projEquiv (invOp L)).injective ?_⟩
  rw [projEquiv_apply,MulEquiv.apply_symm_apply]
  exact hf x

end Model
end
end FreeCenter
