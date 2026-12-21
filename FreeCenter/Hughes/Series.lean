module

public import FreeCenter.Hughes.Antidiagonal

/-! Skew Malcev–Neumann multiplication over any bi-ordered group for
`rem:L537`. The additive group is a Hahn series group. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


namespace MN

open scoped Pointwise

variable {G A : Type*} [Group G] [LinearOrder G] [MulLeftStrictMono G]
  [MulRightStrictMono G] [DivisionRing A] [MulSemiringAction G A]

/-- Series with well-ordered support in a possibly noncommutative group. -/
def Series (G : Type*) (A : Type*) [LinearOrder G] [DivisionRing A] := HahnSeries G A

local notation "S" => Series G A

instance : AddCommGroup S := inferInstanceAs (AddCommGroup (HahnSeries G A))

def base (x : S) : HahnSeries G A := x

def coeff (x : S) := (base x).coeff

def supp (x : S) := Function.support (coeff x)

def mono (g : G) (a : A) : S := HahnSeries.single g a

instance : One S := ⟨mono 1 1⟩

omit [Group G] [MulLeftStrictMono G] [MulRightStrictMono G] [MulSemiringAction G A] in
theorem pwo (x : S) : (supp x).IsPWO := (base x).isPWO_support

section
omit [MulLeftStrictMono G] [MulRightStrictMono G] [MulSemiringAction G A]

omit [Group G] in
theorem ext {x y : S} (h : ∀ a, coeff x a = coeff y a) : x = y :=
  HahnSeries.ext (funext h)

omit [Group G] in
@[simp] theorem coeff_zero (g : G) : coeff (0 : S) g = 0 := rfl
omit [Group G] in
@[simp] theorem coeff_add (x y : S) (g : G) : coeff (x+y) g = coeff x g + coeff y g := rfl
omit [Group G] in
@[simp] theorem coeff_neg (x : S) (g : G) : coeff (-x) g = -coeff x g := rfl
omit [Group G] in
@[simp] theorem coeff_sub (x y : S) (g : G) : coeff (x-y) g = coeff x g - coeff y g := rfl

omit [Group G] in
theorem coeff_mono (g : G) (a : A) (z : G) : coeff (mono g a) z = if z = g then a else 0 := by
  by_cases he : z = g
  · subst z; rw [ite_eq_left rfl]; exact HahnSeries.coeff_single_same ..
  · rw [ite_eq_right he]; exact HahnSeries.coeff_single_of_ne he

theorem coeff_one (z : G) : coeff (1 : S) z = if z = 1 then 1 else 0 :=
  coeff_mono _ _ _

instance : Nontrivial S :=
  ⟨1,0,fun h => one_ne_zero (α := A) (by
    simpa [coeff_one] using congrArg (fun x : S => coeff x 1) h)⟩

end

instance : Mul S where
  mul x y := (⟨_,summable_star (base x) (base y)⟩ : HahnSeries G A)

theorem coeff_mul (x y : S) (z : G) :
    coeff (x*y) z = ∑ᶠ g, coeff x g * g • coeff y (g⁻¹*z) := rfl

theorem supp_mul (x y : S) : supp (x*y) ⊆ supp x • supp y :=
  support_star (base x) (base y)

theorem finite (x y : S) (z : G) :
    Function.HasFiniteSupport (fun g => coeff x g * g • coeff y (g⁻¹*z)) :=
  finite_term (base x) (base y) z

theorem assoc (x y z : S) : x * y * z = x * (y * z) := by
  apply ext
  intro u
  let f := fun t g : G => coeff x g * g • coeff y (g⁻¹*t) * t • coeff z (t⁻¹*u)
  calc
    coeff (x*y*z) u = ∑ᶠ t, ∑ᶠ g, f t g := by
      rw [coeff_mul]
      apply finsum_congr
      intro t
      rw [coeff_mul,finsum_mul]
    _ = ∑ᶠ g, ∑ᶠ t, f t g := triple (base x) (base y) (base z) u
    _ = coeff (x*(y*z)) u := by
      rw [coeff_mul]
      apply finsum_congr
      intro g
      rw [coeff_mul,smul_finsum' _ (finite y z _),mul_finsum,
        ← finsum_comp_equiv (Equiv.mulLeft g)]
      apply finsum_congr
      intro a
      simp only [f,show (Equiv.mulLeft g) a = g*a from rfl,inv_mul_cancel_left,mul_inv_rev,
        mul_assoc,smul_mul',mul_smul]

theorem mono_left (a : A) (g : G) (x : S) (z : G) :
    coeff (mono g a * x) z = a * g • coeff x (g⁻¹*z) := by
  rw [coeff_mul, finsum_eq_single _ g, coeff_mono,ite_eq_left rfl]
  intro t ht
  rw [coeff_mono,ite_eq_right ht,zero_mul]

theorem mono_right (x : S) (h : G) (a : A) (z : G) :
    coeff (x * mono h a) z = coeff x (z*h⁻¹) * (z*h⁻¹) • a := by
  rw [coeff_mul, finsum_eq_single _ (z*h⁻¹), coeff_mono,mul_inv_rev,inv_inv,
    mul_assoc,inv_mul_cancel,mul_one,ite_eq_left rfl]
  intro t ht
  have hn : t⁻¹*z ≠ h := fun he => ht (by rw [← he,mul_inv_rev,inv_inv,mul_inv_cancel_left])
  rw [coeff_mono,ite_eq_right hn,smul_zero,mul_zero]

instance : Ring S where
  mul_assoc := assoc
  one_mul x := ext fun g => by
    change coeff (mono _ _ * x) g = _
    rw [mono_left,inv_one,one_mul,one_smul,one_mul]
  mul_one x := ext fun g => by
    change coeff (x * mono _ _) g = _
    rw [mono_right,inv_one,mul_one,smul_one,mul_one]
  zero_mul x := ext fun g => by simp [coeff_mul]
  mul_zero x := ext fun g => by simp [coeff_mul]
  left_distrib x y z := ext fun g => by
    simp only [coeff_add,coeff_mul,smul_add,mul_add]
    exact finsum_add_distrib (finite _ _ _) (finite _ _ _)
  right_distrib x y z := ext fun g => by
    simp only [coeff_add,coeff_mul,add_mul]
    exact finsum_add_distrib (finite _ _ _) (finite _ _ _)

end MN
end Hughes
end
end FreeCenter
