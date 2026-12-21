module

public import FreeCenter.AbelianGrowth
public import FreeCenter.SkewSimple
public import Mathlib.Algebra.FreeAbelianGroup.UniqueSums
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.OreLocalization.OreSet

/-! No zero divisors and the left Ore condition for skew group rings of
free abelian groups (`aux:fractions`, `lem:coeff`). -/

@[expose] public section

namespace FreeCenter.SkewGroup

open SkewMonoidAlgebra
open scoped Pointwise nonZeroDivisors

variable {A G : Type*} [DivisionRing A]

local notation "R" => SkewMonoidAlgebra A G

section Domain

variable [Group G] [MulSemiringAction G A]

theorem mul_ne [UniqueProds G] {p q : R} (hp : p ≠ 0) (hq : q ≠ 0) : p*q ≠ 0 := by
  obtain ⟨g, hg, l, hl, hu⟩ := UniqueProds.uniqueMul_of_nonempty
    (Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hp))
    (Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hq))
  have hz : (p*q).coeff (g*l) = p.coeff g * g • q.coeff l := by
    rw [coeff_mul_left, Finsupp.sum, support_coeff, Finset.sum_eq_single_of_mem g hg]
    · rw [inv_mul_cancel_left]
    intro a ha hn
    have hc : q.coeff (a⁻¹ * (g*l)) = 0 := by
      apply notMem_support_iff.mp
      intro hx
      exact hn (hu ha hx (mul_inv_cancel_left _ _)).1
    rw [hc, smul_zero, mul_zero]
  have hne : g • q.coeff l ≠ 0 := by
    intro he
    exact mem_support_iff.mp hl (by simpa using congrArg (g⁻¹ • ·) he)
  intro he
  rw [he, coeff_zero, zero_apply] at hz
  exact mul_ne_zero (mem_support_iff.mp hg) hne hz.symm

instance noZeroDivisors [UniqueProds G] : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro p q he
    by_cases h : p = 0
    · exact Or.inl h
    · exact Or.inr (by_contra fun hq => mul_ne h hq he)

end Domain

noncomputable section

/-- Fill the specified finite set of coefficient positions. -/
def fill (t : Finset G) (x : t → A) : R := ∑ a : t, single a.val (x a)

theorem fill_coeff (t : Finset G) (x : t → A) (a : G) :
    (fill t x).coeff a = ∑ g : t, (single g.val (x g)).coeff a := by
  change coeffAddEquiv (fill t x) a = _
  rw [fill, _root_.map_sum, sum_apply]
  rfl

theorem fill_at (t : Finset G) (x : t → A) (a : t) : (fill t x).coeff a.val = x a := by
  classical
  rw [fill_coeff, Finset.sum_eq_single a]
  · simp
  · intro b _ h
    rw [coeff_single_apply, ite_eq_right (fun he => h (Subtype.ext he.symm))]
  · simp

theorem fill_support (t : Finset G) (x : t → A) : (fill t x).support ⊆ t := by
  classical
  intro a ha
  by_contra hn
  apply mem_support_iff.mp ha
  rw [fill_coeff]
  exact Finset.sum_eq_zero fun g _ => by
    rw [coeff_single_apply, ite_eq_right (fun he : a = g.val => hn (he.symm ▸ g.prop))]

theorem fill_add (t : Finset G) (x y : t → A) : fill t (x+y) = fill t x + fill t y := by
  simp only [fill, Pi.add_apply, single_add, Finset.sum_add_distrib]

theorem fill_smul (t : Finset G) (a : A) (x : t → A) : fill t (a • x) = a • fill t x := by
  simp only [fill, Pi.smul_apply, Finset.smul_sum, smul_single]

section Ore

variable [CommMonoid G] [MulSemiringAction G A]

/-- Difference of two left multiples, read on a finite set of indices. -/
def compare (t u : Finset G) (p q : R) : (t ⊕ t → A) →ₗ[A] u → A where
  toFun x a := (fill t (x ∘ Sum.inl) * p - fill t (x ∘ Sum.inr) * q).coeff a
  map_add' x y := by
    funext a
    change (fill t (x ∘ Sum.inl + y ∘ Sum.inl) * p -
      fill t (x ∘ Sum.inr + y ∘ Sum.inr) * q).coeff a = _
    rw [fill_add, fill_add, add_mul, add_mul, ← sub_add_sub_comm, coeff_add, add_apply]
    rfl
  map_smul' a x := by
    funext b
    change (fill t (a • (x ∘ Sum.inl)) * p - fill t (a • (x ∘ Sum.inr)) * q).coeff b = _
    rw [fill_smul, fill_smul, smul_mul_assoc, smul_mul_assoc, ← smul_sub, coeff_smul, smul_apply]
    rfl

/-- Choose a finite box in the subgroup of the joint support. The
coefficient system for up = vq has more variables than equations. -/
theorem common_multiple [NoZeroDivisors R] (p q : R) (hq : q ≠ 0) :
    ∃ u v : R, u ≠ 0 ∧ u * p = v * q := by
  classical
  let s := p.support ∪ q.support
  obtain ⟨t, ht⟩ := AbelianGrowth.doubling s
  let f := compare t (t*s) p q
  have hn : f.ker ≠ ⊥ := by
    intro he
    have := card_le_of_injective A f (LinearMap.ker_eq_bot.mp he)
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at this
    exact ht.not_ge this
  obtain ⟨x, hx, hx'⟩ := f.ker.ne_bot_iff.mp hn
  let u := fill t (x ∘ Sum.inl)
  let v := fill t (x ∘ Sum.inr)
  have he : u * p = v * q := by
    apply SkewMonoidAlgebra.ext
    intro a
    by_cases ha : a ∈ t * s
    · have h : (u * p - v * q).coeff a = 0 :=
        congrFun (LinearMap.mem_ker.mp hx) (⟨a, ha⟩ : ↥(t*s))
      rwa [coeff_sub, sub_apply, sub_eq_zero] at h
    · have hl : (u*p).support ⊆ t*s :=
        (support_mul u p).trans (Finset.mul_subset_mul (fill_support _ _) Finset.subset_union_left)
      have hr : (v*q).support ⊆ t*s :=
        (support_mul v q).trans (Finset.mul_subset_mul (fill_support _ _) Finset.subset_union_right)
      rw [notMem_support_iff.mp (mt (@hl _) ha), notMem_support_iff.mp (mt (@hr _) ha)]
  refine ⟨u, v, ?_, he⟩
  intro hu
  have hv := (mul_eq_zero.mp (he.symm.trans (by rw [hu, zero_mul]))).resolve_right hq
  apply hx'
  funext a
  rcases a with a | a
  · exact (fill_at t (x ∘ Sum.inl) a).symm.trans (by rw [show fill t _ = _ from hu]; rfl)
  · exact (fill_at t (x ∘ Sum.inr) a).symm.trans (by rw [show fill t _ = _ from hv]; rfl)

/-- The Ore data for the submonoid of all nonzero elements. -/
@[instance_reducible] def oreSet [NoZeroDivisors R] :
    OreLocalization.OreSet (nonZeroDivisors R) := Classical.choice (by
  apply OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr
  intro r s
  obtain ⟨u, v, hu, he⟩ := common_multiple r s (nonZeroDivisors.coe_ne_zero s)
  exact ⟨v, ⟨u, mem_nonZeroDivisors_of_ne_zero hu⟩, he⟩)

end Ore
end
end FreeCenter.SkewGroup
