module

public import FreeCenter.Amalgam.Rank
public import FreeCenter.Amalgam.Ring
public import FreeCenter.FreeField
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Division rings amalgamated over a common division subring
(`base:cohn`, lines 268–270). -/

@[expose] public section

namespace FreeCenter.Amalgam

open Module

variable {K A B : Type*} [DivisionRing K] [DivisionRing A] [DivisionRing B]

/-- Swap the two basis indices to obtain one common K-space. The
restriction of scalars on each side need not be central. -/
noncomputable def swapBases [Module K A] [Module K B] {ι κ : Type*}
    (a : Basis ι K A) (b : Basis κ K B) : (κ →₀ A) ≃ₗ[K] (ι →₀ B) :=
  (Finsupp.mapRange.linearEquiv a.repr).trans <|
    (Finsupp.curryLinearEquiv K).symm.trans <|
    (Finsupp.domLCongr (Equiv.prodComm _ _)).trans <|
    (Finsupp.curryLinearEquiv K).trans (Finsupp.mapRange.linearEquiv b.repr.symm)

variable (f : K →+* A) (g : K →+* B)

/-- The presented ring is nonzero: represent A and B on one additive
group by transporting their regular representations along a K-linear
isomorphism. -/
instance product_nontrivial : Nontrivial (Product f g) := by
  let _ : Module K A := Module.compHom A f
  let _ : Module K B := Module.compHom B g
  let a := Basis.ofVectorSpace K A
  let b := Basis.ofVectorSpace K B
  let M := (Basis.ofVectorSpaceIndex K B) →₀ A
  let N := (Basis.ofVectorSpaceIndex K A) →₀ B
  let e : M ≃ₗ[K] N := swapBases a b
  let h : N ≃ₗ[ℤ] M := e.symm.toAddEquiv.toIntLinearEquiv
  let l := Module.toModuleEnd ℤ (S := A) M
  let r := h.conjRingEquiv.toRingHom.comp (Module.toModuleEnd ℤ (S := B) N)
  have he (c : K) : l (f c) = r (g c) := by
    apply LinearMap.ext
    intro x
    change c • x = e.symm (c • e x)
    rw [map_smul, LinearEquiv.symm_apply_apply]
  have := b.index_nonempty
  exact (lift l r he).domain_nontrivial

theorem left_injective : Function.Injective (left f g) := (left f g).injective

theorem right_injective : Function.Injective (rightMap f g) := (rightMap f g).injective

theorem units_range {K R : Type*} [DivisionRing K] [Ring R]
    (i : K →+* R) (a : R) (ha : a ∈ i.range) (hn : a ≠ 0) : IsUnit a := by
  obtain ⟨b, rfl⟩ := RingHom.mem_range.mp ha
  have hb : b ≠ 0 := fun h => hn (h.symm ▸ map_zero i)
  exact (isUnit_iff_ne_zero.mpr hb).map i

theorem range_div {K R : Type*} [DivisionRing K] [Ring R]
    (i : K →+* R) (a : i.range) : IsUnit a ∨ a = 0 := by
  by_cases hn : a = 0
  · exact Or.inr hn
  obtain ⟨b, hb⟩ := RingHom.mem_range.mp a.prop
  have he : i.rangeRestrict b = a := Subtype.ext hb
  have h : b ≠ 0 := by
    intro h
    exact hn (he.symm.trans (h.symm ▸ map_zero i.rangeRestrict))
  exact Or.inl (he ▸ (isUnit_iff_ne_zero.mpr h).map i.rangeRestrict)

/-- The two factor images meet all the hypotheses of the rank argument. -/
def pair : Pair (Product f g) where
  K := ((left f g).comp f).range
  side i := if i then (rightMap f g).range else (left f g).range
  div := range_div _
  le := by
    intro i x hx
    obtain ⟨c, rfl⟩ := RingHom.mem_range.mp hx
    cases i
    · exact (left f g).mem_range_self _
    · exact RingHom.mem_range.mpr ⟨g c, (identify f g c).symm⟩
  units := by
    intro i
    cases i
    · exact units_range (left f g)
    · exact units_range (rightMap f g)
  gen := generate f g
  glue := by
    intro i Q _ u v h
    have hc (c : K) : u (left f g (f c)) = v (rightMap f g (g c)) := by
      rw [← identify]
      exact h _ (((left f g).comp f).mem_range_self c)
    have hd (c : K) : v (left f g (f c)) = u (rightMap f g (g c)) := by
      rw [← identify]
      exact (h _ (((left f g).comp f).mem_range_self c)).symm
    cases i
    · refine ⟨lift (u.comp (left f g)) (v.comp (rightMap f g)) hc, ?_, ?_⟩
      · rintro _ ⟨a, rfl⟩; exact lift_left _ _ hc _
      · rintro _ ⟨b, rfl⟩; exact lift_right _ _ hc _
    · refine ⟨lift (v.comp (left f g)) (u.comp (rightMap f g)) hd, ?_, ?_⟩
      · rintro _ ⟨b, rfl⟩; exact lift_right _ _ hd _
      · rintro _ ⟨a, rfl⟩; exact lift_left _ _ hd _

theorem rankSplit : RankSplit (Product f g) := (pair f g).rankSplit

/-- Full-matrix fraction division ring of the noncommutative amalgam. -/
noncomputable def model := (rankSplit f g).fraction

/-- Universal fraction embedding of A ∗_K B (`base:cohn`). -/
theorem full : FullFraction (model f g).of := (model f g).full

noncomputable def inLeft := (model f g).of.comp (left f g)
noncomputable def inRight := (model f g).of.comp (rightMap f g)

theorem agree (c : K) : inLeft f g (f c) = inRight f g (g c) :=
  congrArg (model f g).of (identify f g c)

/-- The amalgamation conclusion with both embeddings, without assuming
the existence of any common overring. -/
theorem embeddings :
    Function.Injective (inLeft f g) ∧ Function.Injective (inRight f g) ∧
      (inLeft f g).comp f = (inRight f g).comp g :=
  ⟨(inLeft f g).injective, (inRight f g).injective, RingHom.ext (agree f g)⟩

end FreeCenter.Amalgam
