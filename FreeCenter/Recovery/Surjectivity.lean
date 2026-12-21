module

public import FreeCenter.Recovery.Glue
public import FreeCenter.Stuth.Result

/-! Application of `base:stuth` in A and C. Subnormality,
noncentrality and invariance are checked in both orientations. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Recovery

open scoped commutatorElement

variable {k D G V L : Type*} [Field k] [DivisionRing D] [Algebra k D] [Group G]
    [DivisionRing V] [Algebra k V] [DivisionRing L]


theorem Setting.nontrivial (S : Setting k D G L) (P : Component k V S.inc) :
    ∃ x, S.Φ x ≠ 1 := by
  obtain ⟨t,ht⟩ := P.trans
  exact ⟨P.j t,fun he => transcendental_not_scalar (show Transcendental k (t : V) from ht)
    ((S.restricted_kernel P _).mp he)⟩

variable (i : G →* Dˣ) (p : G →* ProjectiveUnits L) (f : D →+* L)
    (he : ∀ x, p x = project L (unitMap f (i x)))

include he in
theorem preimage_eq :
    p.range.comap (project L) = Subgroup.center Lˣ ⊔ ((unitMap f).comp i).range := by
  apply le_antisymm
  · rintro a ⟨x,hx⟩
    rw [he] at hx
    have hc : a * (unitMap f (i x))⁻¹ ∈ Subgroup.center Lˣ :=
      (project_central L).central (MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,hx,mul_inv_cancel]))
    have hr : unitMap f (i x) ∈ ((unitMap f).comp i).range := ⟨x,rfl⟩
    exact (inv_mul_cancel_right a _ ▸ mul_mem (Subgroup.mem_sup_left hc)
      (Subgroup.mem_sup_right hr))
  apply sup_le
  · intro a ha
    exact ⟨1,(map_one p).trans ((QuotientGroup.eq_one_iff _).mpr ha).symm⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨x,he x⟩

include he in
theorem preimage_normalizes : Normalizes (p.range.comap (project L)) f.fieldRange := by
  rintro u ⟨x,hx⟩ _ ⟨a,rfl⟩
  rw [he] at hx
  have hc := CentralKernel.conjugation (project_central L).central hx
  by_cases hn : a = 0
  · simp [hn]
  let b := Units.mk0 _ hn
  refine RingHom.mem_fieldRange.mpr ⟨↑(MulAut.conj (i x) b),?_⟩
  have hh : unitMap f (MulAut.conj (i x) b) = MulAut.conj u (unitMap f b) := by
    rw [← hc,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]
  exact congrArg Units.val hh

theorem preimage_noncentral (hn : ∃ x, p x ≠ 1) :
    ¬p.range.comap (project L) ≤ Subgroup.center Lˣ := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨u,hu⟩ := (project_central L).onto (p x)
  exact fun h => hx (hu.symm.trans ((QuotientGroup.eq_one_iff _).mpr (h ⟨x,hu.symm⟩)))

include he in
theorem surjective (hs : p.range.IsSubnormal) (hn : ∃ x, p x ≠ 1) : Function.Surjective f := by
  have ht := stuth (hs.comap (project L)) (preimage_noncentral p hn) (preimage_normalizes i p f he)
  apply RingHom.fieldRange_eq_top_iff.mp
  apply ht.resolve_left
  intro hc
  obtain ⟨x,hx⟩ := hn
  apply hx
  rw [he]
  apply MonoidHom.mem_ker.mp
  rw [mem_ker_project_iff,← ringCenter_toSubring]
  exact hc (f.mem_fieldRange_self _)

theorem surjective_op (g : D →+* Lᵐᵒᵖ)
    (hg : ∀ x, p x = project L ((invOp L).symm (unitMap g (i x))))
    (hs : p.range.IsSubnormal) (hn : ∃ x, p x ≠ 1) : Function.Surjective g := by
  let e := projEquiv (invOp L)
  apply surjective i (e.toMonoidHom.comp p) g
  · intro x
    change e (p x) = _
    rw [hg,projEquiv_apply,MulEquiv.apply_symm_apply]
  · rw [MonoidHom.range_comp]
    exact hs.map e.surjective
  obtain ⟨x,hx⟩ := hn
  exact ⟨x,fun h => hx (e.injective (h.trans (map_one e).symm))⟩

end Recovery
end
end FreeCenter
