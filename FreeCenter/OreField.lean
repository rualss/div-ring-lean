module

public import FreeCenter.SkewOre
public import FreeCenter.Division
public import Mathlib.RingTheory.SimpleRing.Basic

/-! Division rings of left Ore fractions and their embeddings, for
`aux:fractions`, `lem:coeff` and `prop:division`. -/

@[expose] public section

namespace FreeCenter

open scoped nonZeroDivisors
open OreLocalization

variable {R D : Type*} [Ring R] [DivisionRing D]

/-- An injective map whose target consists of left fractions. -/
structure LeftFractions (i : R →+* D) : Prop where
  injective : Function.Injective i
  represents : ∀ x : D, ∃ a b : R, a ≠ 0 ∧ i a * x = i b

namespace LeftFractions

variable {i : R →+* D}

theorem generate (h : LeftFractions i) : Subfield.closure (Set.range i) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, b, ha, he⟩ := h.represents x
  have ha' := (map_ne_zero_iff i h.injective).mpr ha
  have hx : (i a)⁻¹ * i b ∈ Subfield.closure (Set.range i) :=
    mul_mem (inv_mem (Subfield.subset_closure ⟨_, rfl⟩)) (Subfield.subset_closure ⟨_, rfl⟩)
  rwa [← he, inv_mul_cancel_left₀ ha'] at hx

theorem central (h : LeftFractions i) (a : R) (ha : ∀ b, a*b = b*a) (x : D) :
    i a * x = x * i a := by
  have he : Subfield.closure (Set.range i) ≤ centralizer {i a} := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨b, rfl⟩
    apply mem_centralizer.mpr
    rintro _ rfl
    rw [← map_mul, ha, map_mul]
  rw [h.generate] at he
  exact mem_centralizer.mp (he (Subfield.mem_top x)) (i a) rfl

theorem hom_ext (h : LeftFractions i) {S : Type*} [Semiring S] {f g : D →+* S}
    (he : ∀ a, f (i a) = g (i a)) : f = g := by
  apply RingHom.eq_of_eqOn_of_field_closure_eq_top h.generate
  rintro _ ⟨a, rfl⟩
  exact he a

end LeftFractions

namespace Ore

variable [Nontrivial R] [NoZeroDivisors R] [OreSet R⁰]

/-- The submonoid localized at consists of all nonzero elements. -/
abbrev FieldOf (R : Type*) [Ring R] [OreSet R⁰] := OreLocalization R⁰ R

noncomputable def of (R : Type*) [Ring R] [OreSet R⁰] : R →+* FieldOf R :=
  numeratorRingHom

/-- The canonical embedding has the exact fraction representation. -/
theorem fractions (R : Type*) [Ring R] [Nontrivial R] [NoZeroDivisors R] [OreSet R⁰] :
    LeftFractions (of R) := by
  constructor
  · exact numeratorHom_inj (S := R⁰) inf_le_left
  intro x
  induction x using OreLocalization.ind with
  | c r s =>
    refine ⟨s, r, nonZeroDivisors.coe_ne_zero _, ?_⟩
    change ((s : R) /ₒ (1 : R⁰)) * (r /ₒ s) = r /ₒ (1 : R⁰)
    rw [oreDiv_mul_char _ _ _ _ 1 1 (by simp), one_mul, one_mul]

/-- The canonical extension of a unital embedding into a division ring. -/
noncomputable def lift (f : R →+* D) (hf : Function.Injective f) : FieldOf R →+* D :=
  let u := Units.liftRight (f.toMonoidHom.comp R⁰.subtype)
    (fun s => Units.mk0 _ ((map_ne_zero_iff f hf).mpr (nonZeroDivisors.coe_ne_zero s))) (fun _ => rfl)
  universalHom f u (fun _ => rfl)

omit [NoZeroDivisors R] in
theorem lift_apply (f : R →+* D) (hf : Function.Injective f) (r : R) :
    lift f hf (of R r) = f r := universalHom_commutes _ _ _

/-- Uniqueness with the prescribed map on numerators. -/
theorem exists_unique (f : R →+* D) (hf : Function.Injective f) :
    ∃! g : FieldOf R →+* D, g.comp (of R) = f := by
  refine ⟨lift f hf, RingHom.ext (lift_apply f hf), ?_⟩
  intro g hg
  exact (fractions R).hom_ext fun a => (DFunLike.congr_fun hg a).trans (lift_apply f hf a).symm

/-- Any generated division overring of a left Ore domain is a ring of
left fractions. The map from the localization is forced to be onto. -/
theorem of_generated {i : R →+* D} (hi : Function.Injective i)
    (hg : Subfield.closure (Set.range i) = ⊤) : LeftFractions i := by
  let f := lift i hi
  have he (x) : f (of R x) = i x := lift_apply i hi x
  have hr : f.fieldRange = ⊤ := by
    apply top_unique
    rw [← hg, Subfield.closure_le]
    rintro _ ⟨x, rfl⟩
    exact RingHom.mem_fieldRange.mpr ⟨_, he _⟩
  refine ⟨hi, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := RingHom.fieldRange_eq_top_iff.mp hr x
  obtain ⟨d, b, hd, hb⟩ := (fractions R).represents y
  exact ⟨d, b, hd, by rw [← he, ← he, ← map_mul, hb]⟩

/-- An embedding out of any chosen left fraction model, over the given
ring. The model and the target may have unrelated universes. -/
theorem extend {i : R →+* D} (hi : LeftFractions i)
    {K : Type*} [DivisionRing K] (j : R →+* K) (hj : Function.Injective j) :
    ∃! F : D →+* K, F.comp i = j := by
  let f := lift i hi.injective
  have h (x) : f (of R x) = i x := lift_apply _ hi.injective _
  have hs : Function.Surjective f := by
    rw [← RingHom.fieldRange_eq_top_iff]
    apply top_unique
    rw [← hi.generate, Subfield.closure_le]
    rintro _ ⟨x, rfl⟩
    exact RingHom.mem_fieldRange.mpr ⟨_, h _⟩
  let e := RingEquiv.ofBijective f ⟨f.injective, hs⟩
  let F := (lift j hj).comp e.symm.toRingHom
  have he (x) : F (i x) = j x := by
    have hh : e (of R x) = i x := h x
    change lift j hj (e.symm (i x)) = _
    rw [← hh, RingEquiv.symm_apply_apply, lift_apply]
  exact ⟨F, RingHom.ext he, fun g hg => hi.hom_ext (fun a =>
    (DFunLike.congr_fun hg a).trans (he a).symm)⟩

end Ore
end FreeCenter
