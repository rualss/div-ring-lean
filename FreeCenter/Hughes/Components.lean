module

public import FreeCenter.Hughes.Edge

/-! Homogeneous pieces of the action of a skew group matrix
on a constant row (`rem:L537`). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


open SkewGroup

variable {G A D : Type*} [Group G] [DivisionRing A] [DivisionRing D]
    [MulSemiringAction G A]
local notation "R" => SkewMonoidAlgebra A G

open Matrix Module
variable {n : Type} [Fintype n]

local notation "sg" => SkewMonoidAlgebra.single

/-- A row of right coefficients for one homogeneous piece. -/
def part (P : Matrix n n R) (u : n → A) (g : G) : n → A :=
  fun j => ∑ i, g⁻¹ • (u i * (P i j).coeff g)

def component (f : R →+* D) (P : Matrix n n R) (u : n → A) (g : G) : n → D :=
  vecMul (constants f ∘ u) (P.map fun a => f (sg g (a.coeff g)))

theorem part_formula (f : R →+* D) (P : Matrix n n R) (u : n → A) (g : G) :
    component f P u g = (shifts f g : D) • (constants f ∘ part P u g) := by
  funext j
  change (∑ i, constants f (u i) * f (sg g ((P i j).coeff g))) =
    (shifts f g : D) * constants f (∑ i, g⁻¹ • (u i * (P i j).coeff g))
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [constants_apply,shift_apply,constants_apply,← map_mul,← map_mul,
    SkewMonoidAlgebra.single_mul_single,SkewMonoidAlgebra.single_mul_single,
    one_mul,mul_one,one_smul,smul_inv_smul,one_mul]

open scoped Classical in
def exps (P : Matrix n n R) :=
  Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (P i j).support

omit [Group G] [MulSemiringAction G A] in
theorem mem_exps (P : Matrix n n R) (g : G) :
    g ∈ exps P ↔ ∃ i j, (P i j).coeff g ≠ 0 := by
  simp [exps,SkewMonoidAlgebra.mem_support_iff]

theorem total (f : R →+* D) (P : Matrix n n R) (u : n → A) :
    (∑ g ∈ exps P, component f P u g) =
      vecMul (constants f ∘ u) (P.map f) := by
  classical
  unfold component
  rw [← vecMul_sum]
  congr 1
  ext i j
  rw [Matrix.sum_apply]
  change ∑ g ∈ exps P, f (sg g ((P i j).coeff g)) = f (P i j)
  rw [← map_sum]
  apply congrArg f
  have hs : (P i j).coeff.support ⊆ exps P :=
    fun g hg => (mem_exps P g).mpr ⟨i,j,Finsupp.mem_support_iff.mp hg⟩
  rw [← Finset.sum_subset hs]
  · exact SkewMonoidAlgebra.sum_coeff_single _
  · intro a _ ha
    rw [Finsupp.notMem_support_iff.mp ha,SkewMonoidAlgebra.single_zero]

theorem components_in (f : R →+* D) (P : Matrix n n R) (u : n → A)
    (W : Submodule D (n → D)) (hu : vecMul (constants f ∘ u) (P.map f) ∈ W)
    (he : ∀ g ∈ exps P, g ≠ 1 → component f P u g ∈ W) :
    ∀ g ∈ exps P, constants f ∘ part P u g ∈ W := by
  classical
  intro g hg
  have hh : component f P u g ∈ W := by
    by_cases hn : g = 1
    · have hsum : ∑ t ∈ (exps P).erase g, component f P u t ∈ W :=
        W.sum_mem fun t ht => he t (Finset.mem_erase.mp ht).2
          (by rw [← hn]; exact (Finset.mem_erase.mp ht).1)
      have hd := W.sub_mem hu hsum
      rwa [← total,← Finset.add_sum_erase _ _ hg,add_sub_cancel_right] at hd
    exact he _ hg hn
  rw [part_formula] at hh
  have hm := W.smul_mem (↑(shifts f g)⁻¹ : D) hh
  rwa [smul_smul,Units.inv_mul,one_smul] at hm

end Hughes
end
end FreeCenter
