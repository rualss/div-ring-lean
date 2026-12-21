module

public import FreeCenter.SubgroupFields

/-! Clearing common denominators and proving independence of skew
monomials supported on disjoint cosets (`aux:fractions`). -/

@[expose] public section

namespace FreeCenter

/-- A common *left* denominator for any finite collection in a
division subring of left fractions. -/
theorem clear_denominators {R D ι : Type*} [Ring R] [DivisionRing D]
    (i : R →+* D) (hi : Function.Injective i) (K : Subfield D)
    (hiK : ∀ a, i a ∈ K) (hK : ∀ y ∈ K, ∃ d b, d ≠ 0 ∧ i d * y = i b)
    (s : Finset ι) (v : ι → D) (hv : ∀ j ∈ s, v j ∈ K) :
    ∃ (d : R) (b : ι → R), d ≠ 0 ∧ ∀ j ∈ s, i d * v j = i (b j) := by
  classical
  have : Nontrivial R := i.domain_nontrivial
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun _ => 0, one_ne_zero, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨d, b, hd, he⟩ := ih (fun a ha => hv a (Finset.mem_insert_of_mem ha))
    obtain ⟨e, c, hn, hc⟩ := hK _ (K.mul_mem (hiK d) (hv j (Finset.mem_insert_self _ _)))
    have hne : e*d ≠ 0 := (map_ne_zero_iff i hi).mp (by
      rw [map_mul]
      exact mul_ne_zero ((map_ne_zero_iff i hi).mpr hn) ((map_ne_zero_iff i hi).mpr hd))
    refine ⟨e*d, fun a => if a = j then c else e*b a, hne, ?_⟩
    intro a ha
    dsimp only
    rw [map_mul, mul_assoc]
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rwa [ite_eq_left rfl]
    rw [ite_eq_right (fun h : a = j => hj (h ▸ ha)), he a ha, map_mul]

namespace SkewGroup

open SkewMonoidAlgebra

variable {G A D ι : Type*} [DivisionRing A] [DivisionRing D] [CommGroup G]
  [MulSemiringAction G A] [UniqueProds G]

theorem clear_subgroup (f : SkewMonoidAlgebra A G →+* D) (hf : Function.Injective f)
    (H : Subgroup G) (s : Finset ι) (v : ι → D) (hv : ∀ j ∈ s, v j ∈ piece f H) :
    ∃ (d : SkewMonoidAlgebra A H) (b : ι → SkewMonoidAlgebra A H), d ≠ 0 ∧
      ∀ j ∈ s, f (fromSubgroup A H d) * v j = f (fromSubgroup A H (b j)) := by
  have := uniqueProds_subgroup H
  obtain ⟨j, he, hj⟩ := piece_is_fractions f hf H
  apply clear_denominators (f.comp (fromSubgroup A H)) (hf.comp (fromSubgroup_injective _ _))
    (piece f H) _ _ s v hv
  · intro a
    rw [← hj, ← he]
    exact j.mem_fieldRange_self _
  · intro y hy
    rw [← hj, RingHom.mem_fieldRange] at hy
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨d, b, hd, hx⟩ := (fractions A H).represents x
    exact ⟨d, b, hd, by rw [← he, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, hx]⟩

omit [UniqueProds G] in
theorem disjoint_cosets (H : Subgroup G) (s : Finset ι) (g : ι → G)
    (hg : ∀ i ∈ s, ∀ j ∈ s, g i * (g j)⁻¹ ∈ H → i = j)
    (b : ι → SkewMonoidAlgebra A H)
    (he : ∑ j ∈ s, fromSubgroup A H (b j) * single (g j) 1 = 0) :
    ∀ j ∈ s, b j = 0 := by
  classical
  intro j hj
  apply SkewMonoidAlgebra.ext
  intro a
  have hc := congrArg (fun z : SkewMonoidAlgebra A G => coeffAddEquiv z (a.val * g j)) he
  rw [_root_.map_sum, map_zero, sum_apply, zero_apply, Finset.sum_eq_single_of_mem j hj] at hc
  · change (fromSubgroup A H (b j) * single (g j) 1).coeff (a.val * g j) = 0 at hc
    rw [coeff_mul_single, mul_inv_cancel_right, fromSubgroup_coeff, MulSemiringAction.smul_one,
      mul_one] at hc
    exact hc
  · intro i hi hn
    have h : a.val * g j * (g i)⁻¹ ∉ H := by
      intro hx
      rw [mul_assoc] at hx
      have := H.mul_mem (H.inv_mem a.prop) hx
      rw [inv_mul_cancel_left] at this
      exact hn (hg j hj i hi this).symm
    change (fromSubgroup A H (b i) * single (g i) 1).coeff (a.val * g j) = 0
    rw [coeff_mul_single, fromSubgroup_outside _ _ h, zero_mul]

/-- Distinct cosets remain independent even after passing to fractions
on the subgroup. -/
theorem coset_independence (f : SkewMonoidAlgebra A G →+* D) (hf : Function.Injective f)
    (H : Subgroup G) (s : Finset ι) (g : ι → G)
    (hg : ∀ i ∈ s, ∀ j ∈ s, g i * (g j)⁻¹ ∈ H → i = j)
    (v : ι → D) (hv : ∀ j ∈ s, v j ∈ piece f H)
    (he : ∑ j ∈ s, v j * (shifts f (g j) : D) = 0) :
    ∀ j ∈ s, v j = 0 := by
  obtain ⟨d, b, hd, hb⟩ := clear_subgroup f hf H s v hv
  have hn : f (fromSubgroup A H d) ≠ 0 := (map_ne_zero_iff f hf).mpr
    ((map_ne_zero_iff _ (fromSubgroup_injective A H)).mpr hd)
  have he' : ∑ j ∈ s, fromSubgroup A H (b j) * single (g j) 1 = 0 := by
    apply hf
    rw [_root_.map_sum, map_zero]
    conv_rhs => rw [← mul_zero (f (fromSubgroup A H d)), ← he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [← mul_assoc, hb j hj, map_mul, shift_apply]
  intro j hj
  have hh := hb j hj
  rw [disjoint_cosets H s g hg b he' j hj, map_zero, map_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left hn

/-- The Laurent variable assertion. Powers with distinct integer
exponents are independent whenever no nonzero power belongs to H. -/
theorem laurent_independence (f : SkewMonoidAlgebra A G →+* D) (hf : Function.Injective f)
    (H : Subgroup G) (g : G) (hg : ∀ z : ℤ, g ^ z ∈ H → z = 0)
    (s : Finset ℤ) (v : ℤ → D) (hv : ∀ j ∈ s, v j ∈ piece f H)
    (he : ∑ j ∈ s, v j * ((shifts f g : D) ^ j) = 0) :
    ∀ j ∈ s, v j = 0 := by
  apply coset_independence f hf H s (fun j => g^j) _ v hv
  · simpa only [map_zpow, Units.val_zpow_eq_zpow_val] using he
  · intro a _ b _ hab
    rw [← zpow_sub] at hab
    exact sub_eq_zero.mp (hg _ hab)

end SkewGroup
end FreeCenter
