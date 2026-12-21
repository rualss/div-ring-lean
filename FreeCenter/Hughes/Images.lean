module

public import FreeCenter.Hughes.Components

/-! A row space with a smaller possible target space witnesses
rank deficiency after every substitution (`rem:L537`). -/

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

def targetRows (P : Matrix n n R) (u : G → n → A) : Submodule A (n → A) :=
  Submodule.span A {y | ∃ t g : G, g ∈ exps P ∧ part P (u t) g = y}

theorem target_le (f : R →+* D) (P : Matrix n n R) (u : G → n → A) (W : Submodule D (n → D))
    (h : ∀ t g, g ∈ exps P → constants f ∘ part P (u t) g ∈ W) :
    Rows.extend (constants f) (targetRows P u) ≤ W := by
  rw [targetRows,Rows.extend_span,Submodule.span_le]
  rintro _ ⟨_,⟨t,g,hg,rfl⟩,rfl⟩
  exact h t g hg

theorem image_le (f : R →+* D) (P : Matrix n n R) (u : G → n → A) :
    (Rows.extend (constants f) (Submodule.span A (Set.range u))).map
      (P.map f).vecMulLinear ≤ Rows.extend (constants f) (targetRows P u) := by
  rw [Rows.extend_span,Submodule.map_le_iff_le_comap,Submodule.span_le]
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  change vecMul (constants f ∘ u t) (P.map f) ∈ Rows.extend (constants f) (targetRows P u)
  rw [← total]
  apply Submodule.sum_mem
  intro g hg
  rw [part_formula]
  apply Submodule.smul_mem
  exact Rows.basic _ (Submodule.subset_span ⟨t,g,hg,rfl⟩)

theorem no_loss [DecidableEq n] (f : R →+* D) (P : Matrix n n R) (hu : IsUnit (P.map f))
    (u : G → n → A) :
    finrank A (Submodule.span A (Set.range u)) ≤ finrank A (targetRows P u) :=
  le_of_not_gt fun h => Rows.rank_obstruction _ _ h _ _ hu (image_le _ _ _)

end Hughes
end
end FreeCenter
