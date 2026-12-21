module

public import FreeCenter.Recovery.Sources

/-! The two orientations of a division ring isomorphism in
`aux:orientation`, `thm:A`, `thm:B` and `thm:C`. Multiplicative
inversion compensates for the reversed order of products. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open MulOpposite

variable {D L : Type*} [DivisionRing D] [DivisionRing L]


def invOp (L : Type*) [DivisionRing L] : Lˣ ≃* (Lᵐᵒᵖ)ˣ :=
  (MulEquiv.inv' Lˣ).trans Units.opEquiv.symm

theorem invOp_val (x : Lˣ) : (invOp L x).val = op (↑x⁻¹ : L) := rfl
theorem invOp_symm_val (x : (Lᵐᵒᵖ)ˣ) :
    ((invOp L).symm x).val = (unop x.val)⁻¹ := by
  change (↑(Units.opEquiv x).unop⁻¹ : L) = _
  rw [Units.val_inv_eq_inv_val]
  rfl

theorem center_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (x : G) :
    e x ∈ Subgroup.center H ↔ x ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff,Subgroup.mem_center_iff,e.surjective.forall]
  simp only [← map_mul,e.injective.eq_iff]

theorem map_center_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (Subgroup.center G).map e.toMonoidHom = Subgroup.center H := by
  ext1 y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [center_equiv]
  exact ⟨fun ⟨y,hy,he⟩ => (e.injective he : y = x) ▸ hy,fun h => ⟨x,h,rfl⟩⟩

def projEquiv (e : Dˣ ≃* Lˣ) : ProjectiveUnits D ≃* ProjectiveUnits L :=
  QuotientGroup.congr _ _ e (map_center_equiv e)

theorem projEquiv_apply (e : Dˣ ≃* Lˣ) (x : Dˣ) :
    projEquiv e (project D x) = project L (e x) := rfl

/-- The disjoint sum records which orientation was used. -/
abbrev Orientation (D L : Type*) [DivisionRing D] [DivisionRing L] :=
  (D ≃+* L) ⊕ (D ≃+* Lᵐᵒᵖ)

namespace Orientation

def theta : Orientation D L → Dˣ ≃* Lˣ
  | .inl f => Units.mapEquiv f.toMulEquiv
  | .inr f => (Units.mapEquiv f.toMulEquiv).trans (invOp L).symm

theorem direct (f : D ≃+* L) (x : Dˣ) :
    (theta (.inl f) x : L) = f x := rfl

theorem reverse (f : D ≃+* Lᵐᵒᵖ) (x : Dˣ) :
    (theta (.inr f) x : L) = (unop (f x))⁻¹ :=
  invOp_symm_val _

theorem nonempty_iff : Nonempty (Orientation D L) ↔
    Nonempty (L ≃+* D) ∨ Nonempty (L ≃+* Dᵐᵒᵖ) := by
  constructor
  · rintro ⟨f|f⟩
    · exact .inl ⟨f.symm⟩
    exact .inr ⟨(RingEquiv.opOp L).trans (RingEquiv.op f.symm)⟩
  rintro (⟨⟨e⟩⟩|⟨⟨e⟩⟩)
  · exact ⟨.inl e.symm⟩
  exact ⟨.inr ((RingEquiv.opOp D).trans (RingEquiv.op e.symm))⟩

end Orientation

end
end FreeCenter
