module

public import FreeCenter.Density.Character

/-! The integral lattice W and its images under GL₂ of the series
ring, in the right E-space of columns (`lem:density`, lines 1279–1284). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam MulOpposite

namespace Twins
namespace Lattice

open Series Plane

variable {k : Type v} [Field k] (T : Twins.{u} k)

local notation "V" => Fin 2 → T.Series

@[instance_reducible] def scalars : Module T.Eᵐᵒᵖ T.Series :=
  Module.compHom T.Series (constant T).op

attribute [local instance] scalars

theorem scalar_apply (a : T.Eᵐᵒᵖ) (x : T.Series) :
    a • x = x * constant T a.unop := rfl

theorem commutes : SMulCommClass T.Eᵐᵒᵖ T.Series T.Series where
  smul_comm a x y := mul_assoc x y (constant T a.unop)

attribute [local instance] commutes

def action (g : T.MatUnits) : (V) ≃ₗ[T.Eᵐᵒᵖ] (V) where
  toFun := g.val.mulVec
  invFun := g.inv.mulVec
  left_inv x := by rw [Matrix.mulVec_mulVec,g.inv_val,Matrix.one_mulVec]
  right_inv x := by rw [Matrix.mulVec_mulVec,g.val_inv,Matrix.one_mulVec]
  map_add' _ _ := Matrix.mulVec_add _ _ _
  map_smul' a x := Matrix.mulVec_smul _ a x

theorem integral_mul {x y : T.Series} (hx : AtLeast 0 x) (hy : AtLeast 0 y) :
    AtLeast 0 (x*y) := (zero_add (0:ℤ)) ▸ hx.mul hy

def W : Submodule T.Eᵐᵒᵖ (V) where
  carrier := {x | ∀ i, AtLeast 0 (x i)}
  zero_mem' _ := AtLeast.zero T _
  add_mem' hx hy i := (hx i).add (hy i)
  smul_mem' a _ hx i := integral_mul _ (hx i) (single_bound T 0 a.unop)

def image (g : T.MatUnits) := (W T).map (action T g).toLinearMap

theorem mem_image (g : T.MatUnits) (x : V) :
    x ∈ image T g ↔ g.inv.mulVec x ∈ W T := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (action T g).symm (action T g y) ∈ W T
    rwa [LinearEquiv.symm_apply_apply]
  intro h
  exact ⟨_,h,(action T g).apply_symm_apply x⟩

theorem image_mul (g h : T.MatUnits) :
    (image T h).map (action T g).toLinearMap = image T (g*h) := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,(Matrix.mulVec_mulVec y g.val h.val).symm⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨_,⟨y,hy,rfl⟩,Matrix.mulVec_mulVec y g.val h.val⟩

theorem image_one : image T 1 = W T := by
  ext x
  rw [mem_image]
  change Matrix.mulVec (1 : Mat T.Series) x ∈ W T ↔ _
  rw [Matrix.one_mulVec]

theorem fixed {g : T.MatUnits}
    (h : ∀ x ∈ W T, g.val.mulVec x ∈ W T)
    (h' : ∀ x ∈ W T, g.inv.mulVec x ∈ W T) : image T g = W T := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact h _ hy
  intro x hx
  exact (mem_image T g x).mpr (h' x hx)

theorem low_mem (a : T.Series) (h : AtLeast 0 a) (x : V) (hx : x ∈ W T) :
    (low a).val.mulVec x ∈ W T := by
  intro i
  fin_cases i
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,low_val] using hx 0
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,low_val] using
      (integral_mul T h (hx 0)).add (hx 1)

theorem fixed_low (a : T.Series) (h : AtLeast 0 a) : image T (low a) = W T :=
  fixed T (low_mem T a h) (low_mem T (-a) h.neg)

theorem fixed_swap : image T swap = W T := by
  suffices hh : ∀ x ∈ W T, (swap : T.MatUnits).val.mulVec x ∈ W T from fixed T hh hh
  intro x hx i
  fin_cases i
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,swap_val] using hx 1
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,swap_val] using hx 0


theorem val_bound (a : T.Seriesˣ) (x : T.Series) :
    AtLeast 0 ((↑a⁻¹ : T.Series) * x) ↔ AtLeast (ord (a : T.Series)) x := by
  by_cases hx : x = 0
  · rw [hx,mul_zero]
    exact iff_of_true (AtLeast.zero T _) (AtLeast.zero T _)
  rw [atLeast_iff (mul_ne_zero (a⁻¹).ne_zero hx),atLeast_iff hx,ord_mul (a⁻¹).ne_zero hx,
    Units.val_inv_eq_inv_val,ord_inv a.ne_zero]
  omega

theorem mem_diag (a b : T.Seriesˣ) (x : V) :
    x ∈ image T (diag a b) ↔
      AtLeast (ord (a : T.Series)) (x 0) ∧ AtLeast (ord (b : T.Series)) (x 1) := by
  rw [mem_image,← val_bound,← val_bound]
  change (∀ i, AtLeast 0 ((diag a⁻¹ b⁻¹).val.mulVec x i)) ↔ _
  simp [Fin.forall_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two,diag_val]

theorem fixed_diag (a b : T.Seriesˣ) (ha : ord (a : T.Series) = 0)
    (hb : ord (b : T.Series) = 0) : image T (diag a b) = W T := by
  ext x
  rw [mem_diag,ha,hb]
  exact (Fin.forall_fin_two (p := fun i => AtLeast 0 (x i))).symm

/-- Left multiplication by diag(t,1) removes the constant term of
the first coordinate. -/
theorem mem_shift (x : V) :
    x ∈ image T (diag (Series.t T) 1) ↔ x ∈ W T ∧ coeff T (x 0) 0 = 0 := by
  rw [mem_diag,ord_t,Units.val_one,ord_one]
  constructor
  · rintro ⟨h₀,h₁⟩
    exact ⟨(Fin.forall_fin_two (p := fun i => AtLeast 0 (x i))).mpr
      ⟨h₀.mono (by decide),h₁⟩,h₀ 0 (by decide)⟩
  rintro ⟨h,hc⟩
  exact ⟨(h 0).succ hc,h 1⟩

def residue : W T →ₗ[T.Eᵐᵒᵖ] T.Eᵐᵒᵖ where
  toFun x := op (coeff T (x.val 0) 0)
  map_add' x y := congrArg op (coeff_add T _ _ _)
  map_smul' a x := by
    change op (coeff T (a • (x.val 0)) 0) = a * op (coeff T (x.val 0) 0)
    rw [scalar_apply,mul_const,zpow_zero,AlgEquiv.one_apply,op_mul,op_unop]

theorem residue_surjective : Function.Surjective (residue T) := by
  intro a
  refine ⟨⟨fun _ => constant T a.unop,fun _ => single_bound T 0 a.unop⟩,?_⟩
  change op (coeff T (constant T a.unop) 0) = a
  rw [coeff_const,ite_eq_left rfl,op_unop]

theorem residue_ker : (residue T).ker =
    (image T (diag (Series.t T) 1)).comap (W T).subtype := by
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_comap,mem_shift]
  change op (coeff T (x.val 0) 0) = 0 ↔ x.val ∈ W T ∧ _
  simp [x.prop]

end Lattice
end Twins
end
end FreeCenter
