module

public import FreeCenter.Series.Topology
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.IsOpenUnits

/-! Generators and row operations for GL₂ over a division ring. The
order of multiplication matters throughout `lem:density` and `lem:four`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Plane

variable {F : Type*} [DivisionRing F]


abbrev Mat (F : Type*) := Matrix (Fin 2) (Fin 2) F
abbrev GL₂ (F : Type*) [DivisionRing F] := (Mat F)ˣ

def low (x : F) : GL₂ F :=
  ⟨!![1,0;x,1],!![1,0;-x,1],by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

def up (x : F) : GL₂ F :=
  ⟨!![1,x;0,1],!![1,-x;0,1],by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

def swap : GL₂ F :=
  ⟨!![0,1;1,0],!![0,1;1,0],by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

def diag (x y : Fˣ) : GL₂ F :=
  ⟨!![(x : F),0;0,(y : F)],!![(x⁻¹ : Fˣ),0;0,(y⁻¹ : Fˣ)],
    by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

theorem low_val (x : F) : (low x : Mat F) = !![1,0;x,1] := rfl
theorem up_val (x : F) : (up x : Mat F) = !![1,x;0,1] := rfl
theorem diag_val (x y : Fˣ) : (diag x y : Mat F) = !![(x : F),0;0,(y : F)] := rfl
theorem swap_val : ((swap : GL₂ F) : Mat F) = !![0,1;1,0] := rfl

@[simp] theorem low_inv (x : F) : (low x)⁻¹ = low (-x) := Units.ext rfl
@[simp] theorem up_inv (x : F) : (up x)⁻¹ = up (-x) := Units.ext rfl
@[simp] theorem swap_inv : (swap : GL₂ F)⁻¹ = swap := Units.ext rfl
@[simp] theorem diag_inv (x y : Fˣ) : (diag x y)⁻¹ = diag x⁻¹ y⁻¹ := Units.ext rfl

@[simp] theorem low_zero : low (0 : F) = 1 := Units.ext Matrix.one_fin_two.symm
@[simp] theorem up_zero : up (0 : F) = 1 := Units.ext Matrix.one_fin_two.symm
@[simp] theorem diag_one : diag (1 : Fˣ) 1 = 1 := Units.ext Matrix.one_fin_two.symm

theorem low_mul (x y : F) : low x * low y = low (x+y) :=
  Units.ext (by simp [low_val])
theorem up_mul (x y : F) : up x * up y = up (x+y) :=
  Units.ext (by simp [up_val,add_comm])
theorem diag_mul (x y z w : Fˣ) : diag x y * diag z w = diag (x*z) (y*w) :=
  Units.ext (by simp [diag_val])
theorem swap_mul_swap : (swap : GL₂ F) * swap = 1 :=
  by simpa only [swap_inv] using inv_mul_cancel (swap : GL₂ F)

theorem swap_low (x : F) : swap * low x * swap = up x :=
  Units.ext (by simp [swap_val,low_val,up_val])

theorem swap_diag (x y : Fˣ) : swap * diag x y * swap = diag y x :=
  Units.ext (by simp [swap_val,diag_val])

theorem diag_low (x y : Fˣ) (z : F) :
    MulAut.conj (diag x y) (low z) = low (y*z*↑x⁻¹) :=
  Units.ext (by simp [MulAut.conj_apply,diag_val,low_val])

theorem diag_up (x y : Fˣ) (z : F) :
    MulAut.conj (diag x y) (up z) = up (x*z*↑y⁻¹) :=
  Units.ext (by simp [MulAut.conj_apply,diag_val,up_val])

theorem low_apply (x : F) (A : Mat F) (j) :
    ((low x : Mat F) * A) 0 j = A 0 j ∧
    ((low x : Mat F) * A) 1 j = x * A 0 j + A 1 j := by
  simp [Matrix.mul_apply,Fin.sum_univ_two,low_val]

theorem swap_apply (A : Mat F) (j) :
    (((swap : GL₂ F) : Mat F) * A) 0 j = A 1 j ∧ (((swap : GL₂ F) : Mat F) * A) 1 j = A 0 j := by
  simp [Matrix.mul_apply,Fin.sum_univ_two,swap_val]

theorem diag_apply (x y : Fˣ) (A : Mat F) (j) :
    ((diag x y : Mat F) * A) 0 j = x * A 0 j ∧
    ((diag x y : Mat F) * A) 1 j = y * A 1 j := by
  simp [Matrix.mul_apply,Fin.sum_univ_two,diag_val]

theorem row_ne (g : GL₂ F) (i) (ha : g.val i 0 = 0) : g.val i 1 ≠ 0 := by
  intro hb
  have he := congrArg (fun A : Mat F => A i i) g.val_inv
  simp [Matrix.mul_apply,Fin.sum_univ_two,ha,hb] at he

theorem col_ne (g : GL₂ F) (i) (ha : g.val 0 i = 0) : g.val 1 i ≠ 0 := by
  intro hb
  have he := congrArg (fun A : Mat F => A i i) g.inv_val
  simp [Matrix.mul_apply,Fin.sum_univ_two,ha,hb] at he

end Plane
end
end FreeCenter
