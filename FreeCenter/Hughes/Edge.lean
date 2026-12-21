module

public import FreeCenter.Hughes.Pencil

/-! The commutator of an edge projection with right multiplication
by a pencil entry factors through the constant coefficient. This
finite rank computation underlies universality in `rem:L537`. -/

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

open Matrix Module
local notation "c" => constants (inc A G)
variable {n : Type} [Fintype n]

variable {ι : Type*} [DecidableEq ι] (b : FreeGroupBasis ι G)

theorem cut_zero (i : ι) (x : S) (hx : coeff x 1 = 0) {p : R} (hp : Pencil b p) :
    cut (gate b i) (x * inc A G p) = cut (gate b i) x * inc A G p := by
  apply ext
  intro z
  have he (g : G) (hg : coeff x g ≠ 0) (h : p.coeff (g⁻¹*z) ≠ 0) :
      z ∈ gate b i ↔ g ∈ gate b i := by
    have hh := gate_iff b i (show g ≠ 1 from fun he => hg (he.symm ▸ hx)) (hp _ h)
    rwa [mul_inv_cancel_left] at hh
  rw [coeff_cut,coeff_mul,coeff_mul]
  split
  next hz =>
    apply finsum_congr
    intro g
    by_cases h : p.coeff (g⁻¹*z) = 0
    · simp [coeff_inc,h]
    by_cases hg : coeff x g = 0
    · simp [coeff_cut,hg]
    rw [cut_in _ ((he _ hg h).mp hz)]
  next hz =>
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro g
    by_cases h : p.coeff (g⁻¹*z) = 0
    · simp [coeff_inc,h]
    by_cases hg : coeff x g = 0
    · simp [coeff_cut,hg]
    rw [cut_out _ (mt (he _ hg h).mpr hz),zero_mul]

theorem cut_const (i : ι) (a : A) : cut (gate b i) (c a) = 0 := by
  apply ext
  intro z
  by_cases hz : z ∈ gate b i
  · have hn : z ≠ 1 := fun h => one_out b i (h ▸ hz)
    rw [cut_in _ hz,coeff_const,coeff_mono,ite_eq_right hn,coeff_zero]
  rw [cut_out _ hz,coeff_zero]

theorem cut_positive (i : ι) (a : A) {p : R} (hp : Pencil b p) :
    cut (gate b i) (c a * inc A G p) = c a * mono (b i) (p.coeff (b i)) := by
  apply ext
  intro z
  rw [coeff_cut,coeff_const,mono_left,mono_left,inv_one,one_mul,one_smul,one_smul,
    coeff_mono,coeff_inc]
  by_cases h : z = b i
  · subst z
    rw [ite_eq_left rfl,ite_eq_left ((gate_generator b i i).mpr rfl)]
  rw [ite_eq_right h,mul_zero]
  split
  next hz =>
    have he : p.coeff z = 0 := not_ne_iff.mp fun hn => h ((gate_short b i (hp _ hn)).mp hz)
    rw [he,mul_zero]
  rfl

theorem edge (i : ι) (x : S) {p : R} (hp : Pencil b p) :
    cut (gate b i) (x * inc A G p) =
      cut (gate b i) x * inc A G p + c (coeff x 1) * mono (b i) (p.coeff (b i)) := by
  have hh : coeff (x - c (coeff x 1)) 1 = 0 := by
    rw [coeff_sub,coeff_const,coeff_mono,ite_eq_left rfl,sub_self]
  have he := cut_zero b i _ hh hp
  rw [sub_mul,map_sub,cut_positive _ _ _ hp,map_sub,cut_const,sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

end MN
end Hughes
end
end FreeCenter
