module

public import FreeCenter.Division
import Mathlib.Tactic.Abel

/-! The characteristic-independent description of a ℤ/2-grading, and the
odd-unit decomposition in `lem:grading` (310–314, 328–329). -/

@[expose] public section

namespace FreeCenter

/-- An additive projector onto the odd part. The product rule says that
the odd part of xy is the sum of the two mixed products. This description
also works in characteristic two. -/
structure Grading (R : Type*) [Ring R] where
  proj : R →+ R
  one : proj 1 = 0
  idem : ∀ x, proj (proj x) = proj x
  mul : ∀ x y, proj (x * y) = (x - proj x) * proj y + proj x * (y - proj y)

namespace Grading

section Ring

variable {R S : Type*} [Ring R] [Ring S] (G : Grading R)

def Even (x : R) : Prop := G.proj x = 0
def Odd (x : R) : Prop := G.proj x = x

/-- A prescription of parity for one entry. Zero belongs to both parts. -/
def HasParity (p : Bool) (x : R) : Prop := if p then G.Odd x else G.Even x

/-- A graded embedding preserves the projection (equivalently both parts). -/
def Preserves (H : Grading S) (i : R →+* S) : Prop := ∀ x, H.proj (i x) = i (G.proj x)

/-- A ring regarded as entirely even. -/
def trivial (R : Type*) [Ring R] : Grading R where
  proj := 0
  one := rfl
  idem := by simp
  mul := by simp

theorem even_part (x : R) : G.Even (x - G.proj x) := by
  rw [Even, map_sub, G.idem, sub_self]

theorem odd_part (x : R) : G.Odd (G.proj x) := G.idem x

theorem parts_unique {a b : R} (ha : G.Even a) (hb : G.Odd b) :
    (a + b) - G.proj (a + b) = a ∧ G.proj (a + b) = b := by
  rw [Even] at ha
  rw [Odd] at hb
  rw [map_add, ha, hb, zero_add, add_sub_cancel_right]
  exact ⟨rfl, rfl⟩

theorem parts (x : R) : ∃! p : R × R, G.Even p.1 ∧ G.Odd p.2 ∧ p.1 + p.2 = x := by
  refine ⟨(x - G.proj x, G.proj x),
    ⟨G.even_part _, G.odd_part _, sub_add_cancel _ _⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb, rfl⟩
  exact Prod.ext (G.parts_unique ha hb).1.symm (G.parts_unique ha hb).2.symm

variable {G} {x y : R}

theorem Even.mul (hx : G.Even x) (hy : G.Even y) : G.Even (x * y) := by
  simp only [Even] at *
  rw [G.mul, hx, hy, zero_mul, mul_zero, add_zero]

theorem Even.mul_odd (hx : G.Even x) (hy : G.Odd y) : G.Odd (x * y) := by
  rw [Even] at hx
  rw [Odd] at hy ⊢
  rw [G.mul, hx, hy, zero_mul, add_zero, sub_zero]

theorem Odd.mul_even (hx : G.Odd x) (hy : G.Even y) : G.Odd (x * y) := by
  rw [Even] at hy
  rw [Odd] at hx ⊢
  rw [G.mul, hx, hy, mul_zero, zero_add, sub_zero]

theorem Odd.mul (hx : G.Odd x) (hy : G.Odd y) : G.Even (x * y) := by
  rw [Odd] at hx hy
  rw [Even, G.mul, hx, hy, sub_self, sub_self, zero_mul, mul_zero, zero_add]

theorem Even.not_odd (hx : G.Even x) (hn : x ≠ 0) : ¬ G.Odd x :=
  fun h => hn (h.symm.trans hx)

theorem Preserves.even {H : Grading S} {i : R →+* S} (hi : G.Preserves H i)
    (hx : G.Even x) : H.Even (i x) := by rw [Even, hi, hx, map_zero]

theorem Preserves.odd {H : Grading S} {i : R →+* S} (hi : G.Preserves H i)
    (hx : G.Odd x) : H.Odd (i x) := by rw [Odd, hi, hx]

variable (G)

/-- The sign involution of `lem:grading` (in characteristic two this is
the identity, so its eigenspaces alone do not describe the grading). -/
def sign : R ≃+* R where
  toFun x := x - G.proj x - G.proj x
  invFun x := x - G.proj x - G.proj x
  left_inv x := by simp only [map_sub, G.idem]; abel
  right_inv x := by simp only [map_sub, G.idem]; abel
  map_mul' x y := by simp only [G.mul, sub_mul, mul_sub]; abel
  map_add' x y := by simp only [map_add]; abel

theorem sign_apply (x : R) : G.sign x = x - G.proj x - G.proj x := rfl

theorem mul_sign (x y : R) :
    G.proj (x * y) = G.sign x * G.proj y + G.proj x * y := by
  rw [G.mul, sign_apply]
  simp only [sub_mul, mul_sub]
  abel

end Ring

section Division

variable {D : Type*} [DivisionRing D] (G : Grading D)

/-- Projection commutes with rational operations by this twisted inverse
rule. It will also be used for small graded extensions. -/
theorem proj_inv (x : D) : G.proj x⁻¹ = -(G.sign x)⁻¹ * (G.proj x * x⁻¹) := by
  by_cases hn : x = 0
  · simp [hn]
  have h := G.mul_sign x x⁻¹
  rw [mul_inv_cancel₀ hn, G.one, eq_comm, add_eq_zero_iff_eq_neg] at h
  rw [neg_mul, ← neg_eq_iff_eq_neg.mpr h, mul_neg, neg_neg,
    inv_mul_cancel_left₀ (fun e : G.sign x = 0 => hn (G.sign.injective (e.trans (map_zero _).symm)))]

variable {G} {x : D}

theorem Even.inv (hx : G.Even x) : G.Even x⁻¹ := by
  rw [Even, G.proj_inv, hx, zero_mul, mul_zero]

theorem Odd.inv (hx : G.Odd x) : G.Odd x⁻¹ := by
  by_cases hn : x = 0
  · simp [Odd, hn]
  have h := G.mul x x⁻¹
  rw [mul_inv_cancel₀ hn, G.one, hx, sub_self, zero_mul, zero_add] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hn)).symm

variable (G)

/-- The even division subring V₀. -/
def even : Subfield D where
  carrier := {x | G.Even x}
  one_mem' := G.one
  mul_mem' := fun hx hy => Even.mul hx hy
  zero_mem' := map_zero _
  add_mem' := by
    intro x y hx hy
    exact (map_add G.proj x y).trans (by rw [show G.proj x = 0 from hx, show G.proj y = 0 from hy,
      add_zero])
  neg_mem' := by
    intro x hx
    exact (map_neg G.proj x).trans (by rw [show G.proj x = 0 from hx, neg_zero])
  inv_mem' := fun _ hx => Even.inv hx

@[simp] theorem mem_even : x ∈ G.even ↔ G.Even x := Iff.rfl

/-- The second assertion of `lem:grading` in coordinates. Every element
has a unique expression a + b s with both coefficients even. -/
theorem odd_decomposition {s : D} (hs : G.Odd s) (hn : s ≠ 0) (z : D) :
    ∃! p : G.even × G.even, (p.1 : D) + (p.2 : D) * s = z := by
  let a : G.even := ⟨z - G.proj z, G.even_part z⟩
  let b : G.even := ⟨G.proj z * s⁻¹, (G.odd_part z).mul hs.inv⟩
  refine ⟨(a, b), ?_, ?_⟩
  · change z - G.proj z + G.proj z * s⁻¹ * s = z
    rw [inv_mul_cancel_right₀ hn, sub_add_cancel]
  · rintro ⟨c, d⟩ he
    change (c : D) + (d : D) * s = z at he
    have hu := G.parts_unique (G.mem_even.mp c.prop) ((G.mem_even.mp d.prop).mul_odd hs)
    rw [he] at hu
    apply Prod.ext
    · exact Subtype.ext hu.1.symm
    · apply Subtype.ext
      change (d : D) = G.proj z * s⁻¹
      rw [hu.2, mul_inv_cancel_right₀ hn]

end Division
end Grading
end FreeCenter
