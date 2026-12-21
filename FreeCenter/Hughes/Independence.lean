module

public import FreeCenter.Hughes.Cut

/-! Hughes freeness in `rem:L537`. We prove a stronger statement,
for all subgroups and both sides of multiplication. In particular
this applies to a normal subgroup of a finitely generated subgroup
with infinite cyclic quotient and any lift of a generator. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


open SkewGroup

variable {G A D : Type*} [Group G] [DivisionRing A] [DivisionRing D]
    [MulSemiringAction G A]
local notation "R" => SkewMonoidAlgebra A G

/-- Both power independence statements use the actual division
closure of the subgroup ring, with no restriction on the subgroup
or the ambient group apart from the infinite coset condition. -/
def HughesFree (f : R →+* D) : Prop :=
  ∀ (H : Subgroup G) (g : G), (∀ n : ℤ, g^n ∈ H → n = 0) →
  ∀ (s : Finset ℤ) (v : ℤ → D), (∀ j ∈ s, v j ∈ piece f H) →
    (∑ j ∈ s, v j * (shifts f g : D)^j = 0 ∨
     ∑ j ∈ s, (shifts f g : D)^j * v j = 0) → ∀ j ∈ s, v j = 0

namespace MN

variable [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]
    {ι : Type*}
local notation "S" => Series G A

def atGroup (g : G) : S →+ A := AddMonoidHom.mk' (fun x => coeff x g) (fun _ _ => rfl)

theorem left_independent (H : Subgroup G) (s : Finset ι) (g : ι → G)
    (hg : ∀ i ∈ s, ∀ j ∈ s, g i * (g j)⁻¹ ∈ H → i = j)
    (v : ι → S) (hv : ∀ j ∈ s, v j ∈ piece (inc A G) H)
    (he : ∑ j ∈ s, v j * (shifts (inc A G) (g j) : S) = 0) :
    ∀ j ∈ s, v j = 0 := by
  intro j hj
  apply ext
  intro a
  by_cases ha : a ∈ H
  · have hh := congrArg (atGroup (a*g j)) he
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem j hj] at hh
    · change coeff (v j * _) (a*g j) = 0 at hh
      rw [shift_mono,mono_right,mul_inv_cancel_right,smul_one,mul_one] at hh
      exact hh
    · intro i hi hn
      change coeff (v i * _) (a*g j) = 0
      rw [shift_mono,mono_right,smul_one,mul_one]
      by_contra ht
      have hh := H.mul_mem (H.inv_mem ha) (supported H (hv i hi) ht)
      rw [mul_assoc a,inv_mul_cancel_left] at hh
      exact hn (hg j hj i hi hh).symm
  exact not_ne_iff.mp fun hn => ha (supported H (hv j hj) hn)

theorem right_independent (H : Subgroup G) (s : Finset ι) (g : ι → G)
    (hg : ∀ i ∈ s, ∀ j ∈ s, (g i)⁻¹ * g j ∈ H → i = j)
    (v : ι → S) (hv : ∀ j ∈ s, v j ∈ piece (inc A G) H)
    (he : ∑ j ∈ s, (shifts (inc A G) (g j) : S) * v j = 0) :
    ∀ j ∈ s, v j = 0 := by
  intro j hj
  apply ext
  intro a
  by_cases ha : a ∈ H
  · have hh := congrArg (atGroup (g j*a)) he
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem j hj] at hh
    · change coeff (_ * v j) (g j*a) = 0 at hh
      rw [shift_mono,mono_left,inv_mul_cancel_left,one_mul] at hh
      simpa only [inv_smul_smul,smul_zero,coeff_zero] using congrArg ((g j)⁻¹ • ·) hh
    · intro i hi hn
      change coeff (_ * v i) (g j*a) = 0
      rw [shift_mono,mono_left,one_mul]
      have ht : coeff (v i) ((g i)⁻¹ * (g j*a)) = 0 := by
        by_contra hu
        have hh := H.mul_mem (supported H (hv i hi) hu) (H.inv_mem ha)
        rw [← mul_assoc (g i)⁻¹,mul_inv_cancel_right] at hh
        exact hn (hg i hi j hj hh)
      rw [ht,smul_zero]
  exact not_ne_iff.mp fun hn => ha (supported H (hv j hj) hn)

theorem hughes : HughesFree (inc A G) := by
  intro H g hg s v hv he
  rcases he with he | he
  · apply left_independent H s (fun j => g^j) _ v hv
    · simpa only [map_zpow,Units.val_zpow_eq_zpow_val] using he
    intro i _ j _ h
    rw [← zpow_sub] at h
    exact sub_eq_zero.mp (hg _ h)
  · apply right_independent H s (fun j => g^j) _ v hv
    · simpa only [map_zpow,Units.val_zpow_eq_zpow_val] using he
    intro i _ j _ h
    have hh : g^(j-i) ∈ H := by
      rw [sub_eq_neg_add,zpow_add,zpow_neg]
      exact h
    exact (sub_eq_zero.mp (hg _ hh)).symm

end MN
end Hughes
end
end FreeCenter
