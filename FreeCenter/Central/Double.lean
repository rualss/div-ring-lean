module

public import FreeCenter.Central.Movement
public import FreeCenter.Series.Matrix

/-! The double centralizer of finite subsets, `prop:dc`, and the two
exact centralizer equalities in `cor:center`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


variable {A D : Type*} [DivisionRing A] [DivisionRing D]

theorem centralizer_image (i : A →+* D) (X : Set A) :
    centralizerIn i.fieldRange (i '' X) = (centralizer X).map i := by
  ext x
  constructor
  · rintro ⟨⟨a,rfl⟩,ha⟩
    refine ⟨a,mem_centralizer.mpr (fun b hb => i.injective ?_),rfl⟩
    rw [map_mul,map_mul]
    exact mem_centralizer.mp ha _ ⟨b,hb,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    refine ⟨i.mem_fieldRange_self _,mem_centralizer.mpr ?_⟩
    rintro _ ⟨b,hb,rfl⟩
    rw [← map_mul,← map_mul,mem_centralizer.mp ha b hb]

theorem generated_image {k : Type*} [Field k] [Algebra k A] [Algebra k D]
    (i : A →ₐ[k] D) (X : Set A) :
    (generated k X).map i.toRingHom = generated k (i '' X) := by
  rw [generated,generated,RingHom.map_field_closure,Set.image_union,← Set.range_comp]
  have he : i.toRingHom ∘ algebraMap k A = ⇑(algebraMap k D) := funext i.commutes
  rw [he]; rfl

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

open Twins.Series

variable (L : Limits I) [Nonempty ι]

theorem expansion_support {X : Set L.E} (hx : X.Finite) {z : L.twins.D}
    (hz : z ∈ centralizer (L.twins.inE '' (centralizer X : Set L.E))) :
    ∃ a ∈ generated k X, L.twins.inE a = z := by
  let g (i) := coeff L.twins (L.twins.expansion z).1 i
  let h (i) := coeff L.twins (L.twins.expansion z).2 i
  have he (a) (ha : a ∈ centralizer X) :
      Twins.Series.constant L.twins a * (L.twins.expansion z).1 = (L.twins.expansion z).1 * Twins.Series.constant L.twins a ∧
      Twins.Series.constant L.twins a * (L.twins.expansion z).2 =
        (L.twins.expansion z).2 * Twins.Series.constant L.twins (L.τ a) := by
    have e := congrArg L.twins.expansion (mem_centralizer.mp hz _ ⟨a,ha,rfl⟩)
    rw [Twins.expansion_left,Twins.expansion_right,Prod.mk.injEq] at e
    exact e
  have h₀ (i a) (ha : a ∈ centralizer X) : a*g i = g i * (L.σ^i) a := by
    have e := congrArg (fun x => coeff L.twins x i) (he a ha).1
    rw [const_mul,mul_const] at e
    exact e
  have h₁ (i a) (ha : a ∈ centralizer X) : a*h i = h i * (L.σ^i) (L.τ a) := by
    have e := congrArg (fun x => coeff L.twins x i) (he a ha).2
    rw [const_mul,mul_const] at e
    exact e
  have hg (i) (hi : g i ≠ 0) : i = 0 :=
    L.no_translation hx i (Units.mk0 _ hi) (fun a ha => (ad_eq_iff ..).mpr (h₀ i a ha).symm)
  have hh (i) : h i = 0 := by
    by_contra hn
    exact L.no_reflection hx i (Units.mk0 _ hn) (fun a ha => (ad_eq_iff ..).mpr (h₁ i a ha).symm)
  refine ⟨g 0,?_,?_⟩
  · rw [← L.limit₀.1.double_centralizer X hx]
    apply mem_centralizer.mpr
    intro a ha
    simpa only [zpow_zero,AlgEquiv.one_apply] using h₀ 0 a ha
  · apply L.twins.expansion_injective
    rw [L.twins.expansion_base]
    refine Prod.ext (Twins.Series.ext L.twins ?_) (Twins.Series.ext L.twins ?_)
    · intro n
      change coeff L.twins (Twins.Series.constant L.twins _) n = _
      rw [coeff_const]
      split
      · subst n; rfl
      · next he => exact (Classical.byContradiction fun hn => he (hg n hn) : g n = 0).symm
    · intro n
      exact (coeff_zero _ _).trans (hh n).symm

/-- The subfield formulation with the actual inclusion of E in D. -/
theorem double_image (X : Set L.E) (hx : X.Finite) :
    centralizer (centralizerIn L.twins.inE.toRingHom.fieldRange (L.twins.inE '' X) : Set L.twins.D) =
      generated k (L.twins.inE '' X) := by
  apply le_antisymm _ (generated_le_double ..)
  intro z hz
  change z ∈ centralizer (centralizerIn L.twins.inE.toRingHom.fieldRange
    (L.twins.inE.toRingHom '' X) : Set L.twins.D) at hz
  rw [centralizer_image,Subfield.coe_map] at hz
  rw [← generated_image]
  exact L.expansion_support hx hz

/-- `prop:dc` for any finite ambient set X lying in E. -/
theorem double_centralizer (X : Set L.twins.D) (hx : X.Finite)
    (hi : X ⊆ L.twins.inE.toRingHom.fieldRange) :
    centralizer (centralizerIn L.twins.inE.toRingHom.fieldRange X : Set L.twins.D) = generated k X := by
  have hf := hx.preimage (f := L.twins.inE) L.twins.inE.toRingHom.injective.injOn
  have hh := L.double_image _ hf
  change X ⊆ Set.range L.twins.inE at hi
  rwa [Set.image_preimage_eq_of_subset hi] at hh

theorem centralizer_E :
    centralizer (Set.range L.twins.inE) = (algebraMap k L.twins.D).fieldRange := by
  have h := L.double_centralizer ∅ Set.finite_empty (Set.empty_subset _)
  rw [centralizerIn,centralizer_empty,inf_top_eq,generated_empty] at h
  exact h

theorem center : ringCenter L.twins.D = (algebraMap k L.twins.D).fieldRange := by
  apply le_antisymm
  · rw [← L.centralizer_E]
    exact centralizer_anti (Set.subset_univ _)
  · rintro _ ⟨c,rfl⟩
    exact mem_ringCenter.mpr (fun x => (Algebra.commutes c x).symm)

end Limits
end
end FreeCenter
