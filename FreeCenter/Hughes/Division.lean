module

public import FreeCenter.Hughes.Series
public import Mathlib.Algebra.Group.Submonoid.Pointwise
public import Mathlib.Algebra.Field.Basic

/-! Division of skew series in `rem:L537`. After removing the leading
monomial we solve the geometric-series equation by well-founded recursion
on the generated positive monoid. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


namespace MN

open scoped Pointwise

variable {G A : Type*} [Group G] [LinearOrder G] [MulLeftStrictMono G]
  [MulRightStrictMono G] [DivisionRing A] [MulSemiringAction G A]

local notation "S" => Series G A

/-- Neumann's well-order assertion for a positive generating set. -/
theorem positive_monoid {s : Set G} (h : s.IsPWO) (hp : ∀ g ∈ s, 1 < g) :
    (Submonoid.closure s : Set G).IsPWO := by
  let _ : MulLeftMono G := ⟨fun g _ _ h => (ordered (G := G)).smul_le_smul_left _ _ h g⟩
  let _ : MulRightMono G := ⟨fun g _ _ h => (ordered (G := G)).smul_le_smul_right _ _ h g⟩
  rw [Submonoid.closure_eq_image_prod]
  refine (h.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·)).image_of_monotone_on ?_
  exact fun _ _ _ hl h12 => h12.prod_le_prod fun g hg => (hp g (hl g hg)).le

/-- Solve y = 1 + xy on the monoid. -/
theorem geometric (x : S) (hx : ∀ g ∈ supp x, 1 < g) : ∃ y : S, (1-x) * y = 1 := by
  classical
  let U := Submonoid.closure (supp x)
  have hp : (U : Set G).IsPWO := positive_monoid (pwo x) hx
  have hw : WellFounded (fun a b : U => a.val < b.val) := hp.isWF
  let step (u : U) (v : ∀ t : U, t.val < u.val → A) : A :=
    coeff (1 : S) u.val + ∑ᶠ g : G, coeff x g * g •
      (if h : g⁻¹*u.val ∈ U ∧ g⁻¹*u.val < u.val then v ⟨_,h.1⟩ h.2 else 0)
  let f : U → A := hw.fix (C := fun _ => A) step
  let F : G → A := fun g => if h : g ∈ U then f ⟨g,h⟩ else 0
  have hs : Function.support F ⊆ U := by
    intro g hg
    by_contra hn
    exact hg (dite_eq_right hn)
  let y : S := (⟨F,hp.mono hs⟩ : HahnSeries G A)
  refine ⟨y,?_⟩
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  apply ext
  intro u
  rw [coeff_add, coeff_mul]
  change F u = coeff (1 : S) u + ∑ᶠ g, coeff x g * g • F (g⁻¹*u)
  by_cases hu : u ∈ U
  · rw [show F u = f ⟨u,hu⟩ from dite_eq_left hu,show f ⟨u,hu⟩ = step ⟨u,hu⟩
      (fun a _ => f a) from hw.fix_eq (C := fun _ => A) step _]
    unfold step
    congr 1
    apply finsum_congr
    intro g
    by_cases hg : coeff x g = 0
    · simp [hg]
    have hl : g⁻¹*u < u := by
      have hh := mul_lt_mul_left (hx g hg) (g⁻¹*u)
      rwa [one_mul,mul_inv_cancel_left] at hh
    by_cases h : g⁻¹*u ∈ U
    · rw [dite_eq_left (And.intro h hl), show F (g⁻¹*u) = f ⟨_,h⟩ from dite_eq_left h]
    rw [dite_eq_right (show ¬ (g⁻¹*u ∈ U ∧ g⁻¹*u < u) from fun he => h he.1),
      show F (g⁻¹*u) = 0 from dite_eq_right h]
  · have hn : u ≠ 1 := fun he => hu (he.symm ▸ U.one_mem)
    rw [show F u = 0 from dite_eq_right hu,coeff_one,ite_eq_right hn,zero_add]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro g
    by_cases hg : coeff x g = 0
    · rw [hg,zero_mul]
    have h : g⁻¹*u ∉ U := fun ht => hu (by
      have hh := U.mul_mem (Submonoid.subset_closure (show g ∈ supp x from hg)) ht
      rwa [mul_inv_cancel_left] at hh)
    rw [show F (g⁻¹*u) = 0 from dite_eq_right h,smul_zero,mul_zero]

theorem right_inverse (x : S) (hx : x ≠ 0) : ∃ y, x*y = 1 := by
  have hn : (supp x).Nonempty := by
    by_contra he
    apply hx
    apply ext
    intro g
    exact not_ne_iff.mp (fun h => he ⟨g,h⟩)
  let g := (pwo x).isWF.min hn
  have hg : coeff x g ≠ 0 := (pwo x).isWF.min_mem hn
  let m := mono g⁻¹ (g⁻¹ • (coeff x g)⁻¹)
  have hpos : ∀ u ∈ supp (1-x*m), (1:G) < u := by
    intro u hu
    apply lt_of_not_ge
    intro h
    apply hu
    rw [coeff_sub,sub_eq_zero,coeff_one,show m = _ from rfl,mono_right,inv_inv]
    rcases h.eq_or_lt with rfl | hl
    · rw [ite_eq_left rfl,one_mul,smul_inv_smul,mul_inv_cancel₀ hg]
    · have hlt : u*g < g := (mul_lt_mul_left hl g).trans_eq (one_mul _)
      have hz : coeff x (u*g) = 0 :=
        not_ne_iff.mp fun he => (pwo x).isWF.not_lt_min hn he hlt
      rw [ite_eq_right hl.ne,hz,zero_mul]
  obtain ⟨y,hy⟩ := geometric _ hpos
  rw [sub_sub_cancel] at hy
  exact ⟨m*y,by rw [← mul_assoc,hy]⟩

instance : DivisionRing S := by
  apply DivisionRing.ofIsUnitOrEqZero
  intro x
  apply or_iff_not_imp_right.mpr
  intro hx
  obtain ⟨y,hy⟩ := right_inverse x hx
  have hn : y ≠ 0 := fun h => zero_ne_one (α := S) (by rwa [h,mul_zero] at hy)
  obtain ⟨z,hz⟩ := right_inverse y hn
  have he : x = z := by rw [← mul_one x, ← hz, ← mul_assoc,hy,one_mul]
  exact ⟨⟨x,y,hy,he.symm ▸ hz⟩,rfl⟩

end MN
end Hughes
end
end FreeCenter
