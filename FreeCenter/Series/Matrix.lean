module

public import FreeCenter.Series.Coordinates
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! The two by two matrix embedding of `aux:embedding`, lines 1256–1262.
Rows are acted on from the right. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Matrix

def row (x : T.D) : Fin 2 → T.Series := ![(T.expansion x).1,(T.expansion x).2]

theorem row_left (a : T.Q) (x : T.D) (j : Fin 2) :
    T.row ((a : T.D) * x) j = Series.embed T a * T.row x j := by
  obtain ⟨⟨b,c⟩,rfl⟩ := T.coordinates.surjective x
  rw [← T.coordinates_single a, T.coordinates_mul]
  simp only [zero_mul,add_zero,row,expansion_apply,map_mul]
  fin_cases j <;> rfl

def mat (x : T.D) : Matrix (Fin 2) (Fin 2) T.Series :=
  Matrix.of ![T.row x,T.row ((T.sD : T.D)*x)]

theorem row_mul (x y : T.D) (j : Fin 2) :
    T.row (x*y) j = T.row x 0 * T.mat y 0 j + T.row x 1 * T.mat y 1 j := by
  obtain ⟨⟨a,b⟩,rfl⟩ := T.coordinates.surjective x
  have he (z w) : T.row (z+w) j = T.row z j + T.row w j := by
    unfold row
    rw [map_add]
    fin_cases j <;> rfl
  conv_lhs => rw [coordinates_apply,add_mul,mul_assoc,he,row_left,row_left]
  simp only [row,expansion_apply]
  rfl

theorem mat_formula (q p : T.Q) : T.mat ((q : T.D) + (p : T.D)*T.sD) =
    !![Series.embed T q,Series.embed T p;
       Series.embed T (T.τQ p*T.cQ),Series.embed T (T.τQ q)] := by
  rw [← T.coordinates_apply,mat,coordinates_s]
  simp only [row,expansion_apply]

def matrix : T.D →+* Matrix (Fin 2) (Fin 2) T.Series where
  toFun := T.mat
  map_zero' := by
    ext i j
    simp only [mat,row,mul_zero,map_zero,of_apply]
    fin_cases i <;> fin_cases j <;> rfl
  map_one' := by
    have h := T.mat_formula 1 0
    simpa only [Subfield.coe_one,Subfield.coe_zero,zero_mul,add_zero,map_zero,map_one,
      Matrix.one_fin_two] using h
  map_add' a b := by
    ext i j
    simp only [mat,row,mul_add,map_add,of_apply,Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i
    · exact T.row_mul x y j
    · change T.row ((T.sD : T.D)*(x*y)) j = _
      rw [← mul_assoc]
      exact T.row_mul _ _ j

theorem matrix_injective : Function.Injective T.matrix := T.matrix.injective

abbrev MatUnits := (Matrix (Fin 2) (Fin 2) T.Series)ˣ

def matrixUnits : T.Dˣ →* (Matrix (Fin 2) (Fin 2) T.Series)ˣ :=
  Units.map T.matrix.toMonoidHom

theorem matrixUnits_injective : Function.Injective T.matrixUnits :=
  Units.map_injective (f := T.matrix.toMonoidHom) T.matrix.injective

theorem matrix_Q (q : T.Q) : T.matrix (q : T.D) =
    !![Series.embed T q,0;0,Series.embed T (T.τQ q)] := by
  simpa only [Subfield.coe_zero,zero_mul,add_zero,map_zero] using! T.mat_formula q 0

end Twins
end
end FreeCenter
