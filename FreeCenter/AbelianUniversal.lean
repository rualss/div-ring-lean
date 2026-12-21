module

public import FreeCenter.AbelianBinomial
public import FreeCenter.MatrixCriterion

/-! Universality by specialization of the skew Ore fractions at
`lem:coeff` and `aux:fractions`, also for infinitely many generators.
This uses the ordinary Ore construction and does not assume that
full matrices become invertible over it. -/

@[expose] public section

namespace FreeCenter

open Matrix

/-- Clear one left denominator of a putative kernel row over D. -/
theorem LeftFractions.matrix_unit {R D : Type*} [Ring R] [DivisionRing D]
    {i : R →+* D} (h : LeftFractions i) {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n R} (hk : ∀ p : n → R, p ᵥ* M = 0 → p = 0) :
    IsUnit (M.map i) := by
  apply unit_of_injective_rows
  rw [injective_iff_map_eq_zero]
  intro v hv
  change v ᵥ* M.map i = 0 at hv
  obtain ⟨d,p,hd,hp⟩ := clear_denominators i h.injective ⊤
    (fun _ => Subfield.mem_top _) (fun y _ => h.represents y) Finset.univ v
    (fun _ _ => Subfield.mem_top _)
  have he : i ∘ p = i d • v := funext fun a => (hp a (Finset.mem_univ _)).symm
  have hz : p = 0 := by
    apply hk
    funext a
    apply h.injective
    rw [i.map_vecMul,he,Matrix.smul_vecMul,hv,smul_zero]
    exact (map_zero i).symm
  funext a
  apply mul_left_cancel₀ ((map_ne_zero_iff i h.injective).mpr hd)
  rw [hp a (Finset.mem_univ _),hz,Pi.zero_apply,map_zero,Pi.zero_apply,mul_zero]

namespace SkewGroup

variable {A G D K : Type*} [DivisionRing A] [CommGroup G] [Module.Free ℤ (Additive G)]
    [MulSemiringAction G A] [DivisionRing D] [DivisionRing K]

theorem lifts_matrices {i : SkewMonoidAlgebra A G →+* D} (h : LeftFractions i)
    (j : SkewMonoidAlgebra A G →+* K) : LiftsMatrices i j :=
  fun _ _ _ _ hj => h.matrix_unit (fun _ hp => Binomial.kernel j hj hp)

/-- Any model of the left Ore fractions is universal in the sense
of specializations, for any action on any coefficient division ring. -/
theorem universal_of_fractions {i : SkewMonoidAlgebra A G →+* D} (h : LeftFractions i) :
    UniversalFraction i :=
  ⟨h.injective,h.generate,fun j _ => ⟨((lifts_matrices h j).specialization).choose⟩⟩

theorem universal_fraction (A G : Type*) [DivisionRing A] [CommGroup G]
    [Module.Free ℤ (Additive G)] [MulSemiringAction G A] :
    let _ := uniqueProds_of_free G
    UniversalFraction (inclusion A G) := by
  let _ := uniqueProds_of_free G
  exact universal_of_fractions (fractions A G)

end SkewGroup
end FreeCenter
