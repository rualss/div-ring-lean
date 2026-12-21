module

public import FreeCenter.LocalFractions

/-! The matrix criterion for specializations and extensions in
`rem:full`. Specialization only requires invertibility to lift,
whereas a total map preserves and reflects invertibility. -/

@[expose] public section

namespace FreeCenter

universe u v w

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] {K : Type w} [DivisionRing K]
    {i : R →+* D} {j : R →+* K}

/-- Invertibility at j suffices for invertibility at i. -/
def LiftsMatrices (i : R →+* D) (j : R →+* K) : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n R),
    IsUnit (M.map j) → IsUnit (M.map i)

theorem LiftsMatrices.nonzero (h : LiftsMatrices i j) {x : D} {y : K}
    (l : Linked i j x y) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := l
  exact (a.border.mp (h _ _ (b.border.mpr (isUnit_iff_ne_zero.mpr hy)))).ne_zero

theorem LiftsMatrices.unique (h : LiftsMatrices i j) {x : D} {y z : K}
    (hy : Linked i j x y) (hz : Linked i j x z) : y = z := by
  by_contra he
  exact h.nonzero (hy.add hz.neg) (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr he)
    (add_neg_cancel x)

/-- A local representative with graph exactly the common linear
representations. Neither homomorphism has to invert all full matrices. -/
theorem LiftsMatrices.specialization (h : LiftsMatrices i j) :
    ∃ P : Specialization i j, ∀ x y, P.Rel x y ↔ Linked i j x y :=
  Specialization.of_relation (Linked i j) (Linked.scalar i j)
    (fun a b => h.unique a b) (fun a => a.neg) (fun a b => a.add b)
    (fun a b => a.mul b) (fun a he => a.inv (h.nonzero a he) (mul_inv_cancel₀ he))

/-- The extension form valid for any generating division ring,
even in the absence of full-matrix fractions. -/
theorem matrix_criterion (hi : Subfield.closure (Set.range i) = ⊤) (j : R →+* K) :
    (∃! f : D →+* K, f.comp i = j) ↔
      ∀ (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n R),
        IsUnit (M.map i) ↔ IsUnit (M.map j) := by
  constructor
  · rintro ⟨f,rfl,_⟩ n _ _ M
    exact (unit_map_iff f (M.map i)).symm
  intro h
  have hp : LiftsMatrices i j := fun n _ _ M => (h n M).mpr
  have hq : LiftsMatrices j i := fun n _ _ M => (h n M).mp
  obtain ⟨P,_⟩ := hp.specialization
  obtain ⟨Q,_⟩ := hq.specialization
  obtain ⟨F,he,_⟩ := P.extension Q hi
  refine ⟨F,he,fun g hg => ?_⟩
  apply RingHom.eq_of_eqOn_of_field_closure_eq_top hi
  rintro _ ⟨a,rfl⟩
  exact DFunLike.congr_fun (hg.trans he.symm) a

end FreeCenter
