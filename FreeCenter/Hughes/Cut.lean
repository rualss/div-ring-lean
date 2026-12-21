module

public import FreeCenter.Hughes.Maps

/-! Projections onto sets of group elements. Projection onto a
subgroup proves the support assertion for the division closure in
the Hughes freeness argument of `rem:L537`. -/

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

open SkewGroup
local notation "R" => SkewMonoidAlgebra A G

/-- Keep precisely the terms with indices in s. -/
def cut (s : Set G) : S →+ S := by
  classical
  let f (x : S) (g : G) := if g ∈ s then coeff x g else 0
  have hp (x : S) : (Function.support (f x)).IsPWO := by
    refine (pwo x).mono ?_
    intro g hg he
    exact hg (by simp [f,he])
  apply AddMonoidHom.mk' (fun x => (⟨_,hp x⟩ : HahnSeries G A))
  intro x y
  apply ext
  intro g
  change f (x+y) g = f x g + f y g
  unfold f
  split <;> simp

open scoped Classical in
theorem coeff_cut (s : Set G) (x : S) (g : G) :
    coeff (cut s x) g = if g ∈ s then coeff x g else 0 := rfl

theorem cut_in {s : Set G} (x : S) {g : G} (h : g ∈ s) :
    coeff (cut s x) g = coeff x g := by rw [coeff_cut,ite_eq_left h]

theorem cut_out {s : Set G} (x : S) {g : G} (h : g ∉ s) :
    coeff (cut s x) g = 0 := by rw [coeff_cut,ite_eq_right h]

theorem cut_one (H : Subgroup G) : cut H (1 : S) = 1 := by
  apply ext
  intro g
  by_cases hg : g ∈ H
  · exact cut_in _ hg
  rw [cut_out _ hg,coeff_one,ite_eq_right (show g ≠ 1 from fun he => hg (he.symm ▸ H.one_mem))]

theorem cut_mul (H : Subgroup G) {x : S} (h : supp x ⊆ H) (y : S) :
    cut H (x*y) = x * cut H y := by
  apply ext
  intro z
  rw [coeff_cut,coeff_mul,coeff_mul]
  have hi (g) (hg : coeff x g ≠ 0) : g⁻¹*z ∈ H ↔ z ∈ H := by
    have hu := h (show g ∈ supp x from hg)
    exact ⟨fun hz => by simpa only [mul_inv_cancel_left] using H.mul_mem hu hz,
      fun hz => H.mul_mem (H.inv_mem hu) hz⟩
  split
  next hz =>
    apply finsum_congr
    intro g
    by_cases hg : coeff x g = 0
    · rw [hg,zero_mul,zero_mul]
    rw [cut_in _ ((hi _ hg).mpr hz)]
  next hz =>
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro g
    by_cases hg : coeff x g = 0
    · rw [hg,zero_mul]
    rw [cut_out _ (mt (hi _ hg).mp hz),smul_zero,mul_zero]

theorem support_inv (H : Subgroup G) {x : S} (h : supp x ⊆ H) :
    supp x⁻¹ ⊆ H := by
  have he : x⁻¹ = cut H x⁻¹ := by
    by_cases hx : x = 0
    · rw [hx,inv_zero,map_zero]
    apply mul_left_cancel₀ hx
    rw [← cut_mul H h,mul_inv_cancel₀ hx,cut_one]
  intro z hz
  by_contra hn
  apply hz
  rw [he,cut_out _ hn]

theorem supported (H : Subgroup G) {x : S} (h : x ∈ piece (inc A G) H) :
    supp x ⊆ H := by
  rw [← piece_ring] at h
  induction h using Subfield.closure_induction with
  | mem p hp =>
    obtain ⟨q,rfl⟩ := hp
    intro g hg
    by_contra hn
    exact hg (fromSubgroup_outside _ _ hn)
  | one =>
    intro g hg
    by_contra hn
    apply hg
    rw [coeff_one, ite_eq_right (show g ≠ 1 from fun he => hn (he.symm ▸ H.one_mem))]
  | add a b _ _ ha hb =>
    intro g hg
    by_contra hn
    have he : coeff a g = 0 := not_ne_iff.mp fun h => hn (ha h)
    have he' : coeff b g = 0 := not_ne_iff.mp fun h => hn (hb h)
    exact hg (by rw [coeff_add,he,he',add_zero])
  | neg a _ ha =>
    intro g hg
    exact ha (show coeff a g ≠ 0 from fun he => hg (by rw [coeff_neg,he,neg_zero]))
  | mul a b _ _ ha hb =>
    intro g hg
    obtain ⟨x,hx,y,hy,rfl⟩ := supp_mul _ _ hg
    exact H.mul_mem (ha hx) (hb hy)
  | inv _ _ ha => exact support_inv H ha

end MN
end Hughes
end
end FreeCenter
