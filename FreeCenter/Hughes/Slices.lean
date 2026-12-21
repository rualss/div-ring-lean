module

public import FreeCenter.Hughes.Rank
public import FreeCenter.Hughes.Cut

/-! Read coefficients on the right, so that a left row space over
the coefficient division ring is tested one slice at a time
(`rem:L537`). -/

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

/-- Right coefficient in a skew series. -/
def slice (g : G) : S →+ A where
  toFun x := g⁻¹ • coeff x g
  map_zero' := by rw [coeff_zero,smul_zero]
  map_add' x y := by rw [coeff_add,smul_add]

theorem slice_apply (g : G) (x : S) : slice g x = g⁻¹ • coeff x g := rfl
@[simp] theorem slice_one (x : S) : slice 1 x = coeff x 1 := by rw [slice_apply,inv_one,one_smul]

theorem slice_ext {x y : S} (h : ∀ g, slice g x = slice g y) : x = y := by
  apply ext
  intro g
  simpa only [slice_apply,smul_inv_smul] using congrArg (g • ·) (h g)

theorem slice_right (g : G) (x : S) (a : A) :
    slice g (x * c a) = slice g x * a := by
  rw [coeff_const,slice_apply,mono_right,inv_one,mul_one,smul_mul',inv_smul_smul,slice_apply]

theorem slice_shift (g t : G) (x : S) :
    slice g (mono t 1 * x) = slice (t⁻¹*g) x := by
  rw [slice_apply,mono_left,slice_apply,one_mul,_root_.mul_inv_rev,inv_inv,mul_smul]

theorem slice_vec (g : G) (x : n → S) (B : Matrix n n A) :
    slice g ∘ vecMul x (B.map c) = vecMul (slice g ∘ x) B := by
  funext a
  change slice g (∑ i, x i * c (B i a)) = ∑ i, slice g (x i) * B i a
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => slice_right ..

theorem of_slices (x : n → S) (V : Submodule A (n → A))
    (h : ∀ g : G, slice g ∘ x ∈ V) :
    x ∈ Rows.extend c V := by
  obtain ⟨B,hv,he⟩ := Rows.projection V (constants (inc A G))
  have hh : vecMul x (B.map c) = x := by
    funext a
    apply slice_ext
    intro g
    exact congrFun ((slice_vec g x B).trans (hv _ (h g))) a
  exact hh ▸ he x

def rowSpace (x : n → S) :=
  Submodule.span A (Set.range fun g => slice g ∘ x)

omit [Fintype n] in
theorem slice_mem (x : n → S) (g : G) : slice g ∘ x ∈ rowSpace x :=
  Submodule.subset_span ⟨g,rfl⟩

theorem mem_rows (x : n → S) : x ∈ Rows.extend c (rowSpace x) :=
  of_slices _ _ (slice_mem x)

theorem cut_mem (x : n → S) (t : G) (s : Set G) :
    (fun i => cut s (mono t 1 * x i)) ∈ Rows.extend c (rowSpace x) := by
  apply of_slices
  intro g
  by_cases hg : g ∈ s
  · have hh : slice g ∘ (fun i => cut s (mono t 1 * x i)) = slice (t⁻¹*g) ∘ x := by
      funext i
      rw [Function.comp_apply, Function.comp_apply, ← slice_shift g t, slice_apply,
        cut_in _ hg]
      rfl
    rw [hh]
    exact slice_mem x _
  have hh : slice g ∘ (fun i => cut s (mono t 1 * x i)) = 0 := by
    funext i
    rw [Function.comp_apply,slice_apply,cut_out _ hg,smul_zero]
    rfl
  rw [hh]
  exact zero_mem _

end MN
end Hughes
end
end FreeCenter
