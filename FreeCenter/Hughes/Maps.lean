module

public import FreeCenter.Hughes.Division
public import FreeCenter.SubgroupFields

/-! Skew group rings embed in ordered series, compatibly with
equivariant coefficient extensions (`rem:L537`). -/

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

/-- Include the finitely supported series. -/
def inc (A G : Type*) [DivisionRing A] [Group G] [LinearOrder G] [MulLeftStrictMono G]
    [MulRightStrictMono G] [MulSemiringAction G A] :
    SkewMonoidAlgebra A G →+* Series G A where
  toFun x := (⟨x.coeff, (x.coeff.support.finite_toSet.subset (fun _ hx => Finsupp.mem_support_iff.mpr hx)).isPWO⟩ : HahnSeries G A)
  map_one' := by
    apply ext
    intro g
    change (1 : SkewMonoidAlgebra A G).coeff g = _
    rw [SkewMonoidAlgebra.coeff_one,Finsupp.single_apply,coeff_one]
  map_zero' := by apply ext; intro g; rfl
  map_add' x y := by
    apply ext
    intro g
    change (x+y).coeff g = x.coeff g + y.coeff g
    rw [SkewMonoidAlgebra.coeff_add,add_apply]
  map_mul' x y := by
    apply ext
    intro z
    change (x*y).coeff z = ∑ᶠ g, x.coeff g * g • y.coeff (g⁻¹*z)
    rw [SkewMonoidAlgebra.coeff_mul_left, finsum_eq_sum_of_support_subset _
      (s := x.coeff.support)]
    · rfl
    intro g h
    apply Finsupp.mem_support_iff.mpr
    exact fun he => h (by simp [he])

theorem coeff_inc (x : R) (g : G) : coeff (inc A G x) g = x.coeff g := rfl

theorem inc_single (g : G) (a : A) : inc A G (SkewMonoidAlgebra.single g a) = mono g a := by
  apply ext
  intro t
  rw [coeff_inc, SkewMonoidAlgebra.coeff_single_apply,coeff_mono]

theorem coeff_const (a : A) : constants (inc A G) a = mono 1 a := inc_single ..
theorem shift_mono (g : G) : (shifts (inc A G) g : S) = mono g 1 := inc_single ..

theorem inc_injective : Function.Injective (inc A G) :=
  fun _ _ h => SkewMonoidAlgebra.ext fun g => congrArg (fun x => coeff x g) h

variable {B : Type*} [DivisionRing B] [MulSemiringAction G B]

/-- Equivariant extension of coefficients in all series. -/
def extend (i : A →+* B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a) :
    S →+* Series G B where
  toFun x := (⟨i ∘ coeff x, (pwo x).mono (by
    intro g h he
    exact h (by rw [Function.comp_apply,he,map_zero]))⟩ : HahnSeries G B)
  map_zero' := ext fun _ => map_zero i
  map_one' := by
    apply ext
    intro g
    change i (coeff (1 : S) g) = _
    rw [coeff_one,coeff_one]
    split <;> simp
  map_add' _ _ := ext fun _ => map_add i _ _
  map_mul' x y := by
    apply ext
    intro z
    change i (coeff (x*y) z) = ∑ᶠ g, i (coeff x g) * g • i (coeff y (g⁻¹*z))
    rw [coeff_mul]
    refine (i.toAddMonoidHom.map_finsum (finite x y z)).trans ?_
    exact finsum_congr fun g => (map_mul i _ _).trans (by rw [hi])

theorem extend_inc (i : A →+* B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a) :
    (extend i hi).comp (inc A G) = (inc B G).comp (extendMap i hi) := by
  apply RingHom.ext
  intro x
  apply ext
  intro g
  exact (extend_coeff i hi x g).symm

end MN
end Hughes
end
end FreeCenter
