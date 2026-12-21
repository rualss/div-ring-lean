module

public import FreeCenter.Quotients.Binary

/-! The five clauses of `cor:B1` and the final two-element center
statement `rem:L1764`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Model

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] (M : Model.{u} k C)


open SemidirectProduct

structure Consequences (L : Type w) [DivisionRing L] : Prop where
  finiteIndex : ∀ H : Subgroup M.Dˣ, H.FiniteIndex ↔ ∃ m : ℕ, 0 < m ∧ H = M.Hm m
  units : Nonempty (M.Dˣ ≃* Lˣ) ↔ Nonempty (ProjectiveUnits M.D ≃* ProjectiveUnits L)
  projective : Nonempty (ProjectiveUnits M.D ≃* ProjectiveUnits L) ↔
    Nonempty (M.N ≃* commutator Lˣ)
  derived : Nonempty (M.N ≃* commutator Lˣ) ↔
    Nonempty (L ≃+* M.D) ∨ Nonempty (L ≃+* M.Dᵐᵒᵖ)
  proper : ∀ m : ℕ, m ≠ 1 → ∀ (Z : Subgroup M.Dˣ) (W : Subgroup Lˣ),
    ∀ hz : Z ≤ Scalars k M.D, ∀ hw : W ≤ Subgroup.center Lˣ,
    let _ := Subgroup.normal_of_le_center (hz.trans M.unit_center.ge)
    let _ := Subgroup.normal_of_le_center hw
    IsEmpty (Factors.Quot (M.Hm m) Z ≃* (Lˣ ⧸ W))
  rigidity : ∀ m n, (M.Hm m ≃* M.Hm n) → m = n
  automorphisms : Nonempty (MulAut (projectiveCommutator M.D) ≃* MulAut M.N) ∧
    Nonempty (MulAut M.N ≃* signedAut M.D)
  orientations : Function.Bijective (signed (D := M.D))
  split : ∃ e : kˣ ⋊[M.twistAction] signedAut M.D ≃* MulAut M.Dˣ,
    (∀ a x, e (inl a) x = x * M.scalar a ^ degree M.fields.χ x) ∧
    ∀ f x, e (inr (signed f)) x = Orientation.theta f x
  surjective : ∀ e : projectiveCommutator M.D →* projectiveCommutator M.D,
    Function.Injective e → AlmostSubnormal e.range → Function.Surjective e

theorem corollary_B1 (L : Type w) [DivisionRing L] : M.Consequences L := by
  obtain ⟨hu,hp,hd⟩ := M.equivalences L
  exact ⟨M.finite_index,hu,hp,hd,fun m => M.no_quotient_iso m (L := L),M.levels_rigid,
    ⟨⟨M.projective_derived_aut⟩,⟨M.derived_aut.symm⟩⟩,M.signed_bijective,
    ⟨M.units_aut,M.units_aut_scalar,M.units_aut_theta⟩,M.projective_end⟩

theorem binary_center (h : Nat.card k = 2) (L : Type w) [DivisionRing L] :
    Scalars k M.D = ⊥ ∧ Function.Bijective (derivedProject M.D) ∧
    (Nonempty (M.N ≃* projectiveCommutator L) ↔
      Nonempty (L ≃+* M.D) ∨ Nonempty (L ≃+* M.Dᵐᵒᵖ)) ∧
    IsEmpty (M.N ≃* Lˣ) ∧
    ∀ (H J : Subgroup M.Dˣ) [H.FiniteIndex] [J.FiniteIndex] (e : H ≃* J),
      ∃! f : MulAut M.Dˣ, ∀ x : H, f x.val = (e x).val :=
  ⟨M.trivial_scalar h,M.projective_identification h,M.projective_determines h L,
    M.no_unit_group L,fun _ _ _ _ e => M.extend_finite_index h e⟩

end Model
end
end FreeCenter
