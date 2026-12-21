module

public import FreeCenter.CommFractions
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Boundary of `rem:full`, lines 287–288. The Koszul matrix
of three independent variables is full over the polynomial ring,
but has a nonzero kernel over its ordinary fraction field. -/

@[expose] public section

namespace FreeCenter

namespace Koszul

open Matrix MvPolynomial

universe u

variable (k : Type u) [Field k]

abbrev Poly := MvPolynomial (Fin 3) k

noncomputable def mat : Matrix (Fin 3) (Fin 3) (Poly k) :=
  !![0, X 2, -X 1; -X 2, 0, X 0; X 1, -X 0, 0]

theorem kernel : mat k *ᵥ X = 0 := by
  ext i : 1
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_three,mat] <;> ring

theorem kernel' : X ᵥ* mat k = 0 := by
  ext i : 1
  fin_cases i <;> simp [vecMul,dotProduct,Fin.sum_univ_three,mat] <;> ring

theorem lower : 2 ≤ (mat k).rank ∧ 2 ≤ (mat k)ᵀ.rank := by
  let f : Fin 2 → Fin 3 := ![0,1]
  have h : ((mat k).submatrix f f).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [mat,f,X_ne_zero]
  have h' : ((mat k)ᵀ.submatrix f f).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [mat,f,X_ne_zero]
  constructor
  · have hh := (mat k).rank_submatrix_le f f
    rwa [rank_of_det_ne_zero h,Fintype.card_fin] at hh
  · have hh := (mat k)ᵀ.rank_submatrix_le f f
    rwa [rank_of_det_ne_zero h',Fintype.card_fin] at hh

theorem injective {R : Type*} [CommRing R] [IsDomain R]
    {m : Type} [Fintype m] (hm : Fintype.card m ≤ 2)
    {B : Matrix (Fin 3) m R} {C : Matrix m (Fin 3) R} (h : 2 ≤ (B*C).rank) :
    Function.Injective B.mulVec := by
  apply mulVec_injective_iff.mpr
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, finrank_span_range_col]
  exact le_antisymm (hm.trans (h.trans (rank_mul_le_left B C))) (rank_le_card_width B)

theorem constant_zero (p : Fin 3 → Poly k) (h : ∑ i, p i * X i = 0) (j : Fin 3) :
    constantCoeff (p j) = 0 := by
  have he := congrArg (fun r : Poly k => constantCoeff (pderiv j r)) h
  simp [map_sum,pderiv_X,Pi.single_apply,apply_ite] at he
  exact he


/-- Both factors of a hypothetical small factorization have zero
constant term. This is impossible for a matrix with a linear entry. -/
theorem full : Full (mat k) := by
  intro m _ B C h
  rw [Fintype.card_fin]
  by_contra hn
  have hm : Fintype.card m ≤ 2 := by omega
  have hi := injective hm (show 2 ≤ (B*C).rank by rw [h]; exact (lower k).1)
  have ht := injective hm (show 2 ≤ (Cᵀ*Bᵀ).rank by
    rw [← transpose_mul,h]; exact (lower k).2)
  have hc : C *ᵥ X = 0 := by
    apply hi
    rw [mulVec_mulVec,h,kernel,mulVec_zero]
  have hb : X ᵥ* B = 0 := by
    apply ht
    rw [mulVec_transpose,vecMul_vecMul,h,kernel',mulVec_zero]
  have hC (a b) : constantCoeff (C a b) = 0 :=
    constant_zero k (C a) (congrFun hc a) b
  have hB (a b) : constantCoeff (B a b) = 0 := by
    apply constant_zero k (fun i => B i b) _ a
    simp_rw [mul_comm _ (X _)]
    exact congrFun hb b
  have hm' : ∑ l, B 0 l * C l 1 = X 2 := congrArg (fun M => M 0 1) h
  have he := congrArg (fun r : Poly k => constantCoeff (pderiv 2 r)) hm'
  simp [map_sum,hC,hB] at he

theorem singular {D : Type*} [DivisionRing D] (f : Poly k →+* D)
    (hf : Function.Injective f) : ¬ IsUnit ((mat k).map f) := by
  intro hu
  have hh : f ∘ X = 0 := by
    apply Matrix.mulVec_injective_of_isUnit hu
    rw [mulVec_zero]
    funext a
    rw [← f.map_mulVec,kernel]
    exact map_zero f
  exact X_ne_zero (R := k) (0 : Fin 3) (hf ((congrFun hh 0).trans (map_zero f).symm))

theorem no_full_fraction {D : Type*} [DivisionRing D] (f : Poly k →+* D) :
    ¬ FullFraction f :=
  fun h => singular k f h.injective (h.inverts _ _ (full k))


/-- The extension to the ordinary field of fractions may even
be unique while a full matrix has singular image. Thus bare
universality by specialization is insufficient for the forward
direction of `rem:full` over unrestricted rings. -/
theorem boundary :
    let i := algebraMap (Poly k) (FractionRing (Poly k))
    UniversalFraction i ∧
      (∃! f : FractionRing (Poly k) →+* FractionRing (Poly k), f.comp i = i) ∧
      Full (mat k) ∧ ¬ IsUnit ((mat k).map i) ∧ ¬ InvertsFull i := by
  intro i
  have hi : UniversalFraction i := CommFractions.universal _ _
  refine ⟨hi,⟨RingHom.id _,rfl,?_⟩,full k,singular k i hi.injective,
    fun h => singular k i hi.injective (h _ _ (full k))⟩
  intro f hf
  apply RingHom.eq_of_eqOn_of_field_closure_eq_top hi.generates
  rintro _ ⟨a,rfl⟩
  exact DFunLike.congr_fun hf a

end Koszul
end FreeCenter
