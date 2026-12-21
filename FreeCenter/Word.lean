module

public import FreeCenter.Positive
public import Mathlib.Algebra.Ring.Defs

/-! The parameter identities of §4 and the positive word of §5. -/

@[expose] public section

namespace FreeCenter

variable {G : Type*} [Group G]

/-- First identity in `aux:param`. Here θ is conjugation by s and c = s². -/
theorem param_beta (s r : G) :
    let a := r * (MulAut.conj s r)⁻¹
    MulAut.conj r (s ^ 2) = a * MulAut.conj s a * s ^ 2 := by
  simp only [MulAut.conj_apply, pow_two, mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel, mul_one, inv_mul_cancel_left]

/-- Second identity in `aux:param`, with the evaluations of v at w₀ and w₂
specified by their conjugation formulas in `con:initial`. -/
theorem param_U {Y r c w₀ w₂ : G} (hc : Commute Y c)
    (h₀ : MulAut.conj Y r = w₀) (h₂ : MulAut.conj c w₀ = w₂) :
    MulAut.conj Y (MulAut.conj r c) = w₀ * w₂⁻¹ * c := by
  subst w₂ w₀
  rw [MulAut.conj_apply r, map_mul, map_mul, map_inv, MulAut.conj_apply Y c,
    hc.mul_inv_cancel, MulAut.conj_apply c]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- First calculation in `lem:word`. No relations on Y and Z are needed. -/
theorem word_expand (Y Z : G) :
    let s := Y ^ 2
    let c := s ^ 2
    let S := Z ^ 2
    let U := MulAut.conj Y (S ^ 2)
    Y * Z ^ 8 * Y ^ 3 * Z ^ 2 * Y ^ 3 * Z ^ 4 * Y * Z ^ 2 =
      U ^ 2 * c * (S * s * U * s * S) := by
  simp only [MulAut.conj_apply, pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left]

/-- Second calculation in `lem:word`. The two commutations allow t to
move past c and θ(a), respectively. -/
theorem word_reduce {s t a S : G} (U : G) (hS : S = a * t * s)
    (hi : MulAut.conj s t = t⁻¹) (hc : Commute t (s ^ 2))
    (ha : Commute t (MulAut.conj s a)) :
    S * s * U * s * S =
      a * s ^ 2 * MulAut.conj t U * MulAut.conj s a * s ^ 2 := by
  have h₁ : S * s = a * s ^ 2 * t := by
    rw [hS, mul_assoc, ← pow_two, mul_assoc, hc.eq, mul_assoc]
  have h₂ : s * S = MulAut.conj s a * t⁻¹ * s ^ 2 := by
    rw [hS, ← hi]
    simp only [MulAut.conj_apply, pow_two, mul_assoc, inv_mul_cancel_left]
  rw [mul_assoc (S * s * U), h₁, h₂, MulAut.conj_apply t]
  simp only [← mul_assoc, ← ha.inv_left.eq]

/-- `lem:word` from the row `positive` of `lem:relations`. The shifted U
is conjugation by t and θ on a is conjugation by s. -/
theorem word_of_positive {Y Z s t a β U : G} (hs : Y ^ 2 = s)
    (hS : Z ^ 2 = a * t * s) (hβ : (Z ^ 2) ^ 2 = β) (hU : MulAut.conj Y β = U)
    (hi : MulAut.conj s t = t⁻¹) (hc : Commute t (s ^ 2))
    (ha : Commute t (MulAut.conj s a))
    (pos : U ^ 2 * s ^ 2 * (a * s ^ 2) * MulAut.conj t U * MulAut.conj s a * s ^ 2 = 1) :
    WordRelation Y Z := by
  rw [WordRelation, word_expand, hs, hβ, hU, word_reduce U hS hi hc ha]
  simpa only [mul_assoc] using pos

/-- In the dihedral relation of `aux:ring`, conjugation by s preserves the
centralizer of t. This accounts for both a and θ(a) in `lem:word`. -/
theorem commute_reflected {t s r : G} (hi : MulAut.conj s t = t⁻¹) (hr : Commute t r) :
    Commute t (MulAut.conj s r) := by
  have h : Commute (MulAut.conj s t) (MulAut.conj s r) :=
    (Commute.conj_iff s).mpr hr
  rw [hi] at h
  simpa only [inv_inv] using h.inv_left

/-- The square c commutes with the shift in `aux:ring`. -/
theorem commute_reflection_sq {t s : G} (hi : MulAut.conj s t = t⁻¹) :
    Commute t (s ^ 2) := by
  have h : MulAut.conj (s ^ 2) t = t := by
    rw [pow_two, map_mul, MulAut.mul_apply, hi, map_inv, hi, inv_inv]
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

variable {D : Type*} [Ring D] {Y Z t u s r : Dˣ}

/-- Commutation with u for any coefficient fixed by the shift (`aux:YZ`). -/
theorem commute_one_add (hu : (u : D) = 1 + (t : D)) (hr : Commute t r) : Commute u r := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hu, add_mul, mul_add, one_mul, mul_one]
  exact congrArg ((r : D) + ·) (congrArg Units.val hr.eq)

/-- The change from s to ts in `lem:commutant`, valid in all characteristics. -/
theorem conjugate_reflection (hu : (u : D) = 1 + (t : D))
    (hi : MulAut.conj s t = t⁻¹) : MulAut.conj u s = t * s := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  have h : t * s * t = s := by
    rw [mul_assoc, mul_inv_eq_iff_eq_mul.mp hi, mul_inv_cancel_left]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hu, add_mul, mul_add, one_mul, mul_one,
    ← Units.val_mul, ← Units.val_mul, h, add_comm]

/-- All four fixed coefficients and the formulas for S, S² and π in `aux:YZ`.
The defining equations are x = ur, Z = xYx⁻¹ and s = Y². -/
theorem yz_identities (hu : (u : D) = 1 + (t : D)) (hi : MulAut.conj s t = t⁻¹)
    (hr : Commute t r) (hs : Y ^ 2 = s) (hZ : Z = MulAut.conj (u * r) Y) :
    let a := r * (MulAut.conj s r)⁻¹
    let β := MulAut.conj r (s ^ 2)
    let S := Z ^ 2
    Commute u r ∧ Commute u a ∧ Commute u β ∧ Commute u (s ^ 2) ∧
    S = a * t * s ∧ S ^ 2 = β ∧ S * s⁻¹ = a * t := by
  let a := r * (MulAut.conj s r)⁻¹
  have ha : Commute u a := commute_one_add hu (hr.mul_right (commute_reflected hi hr).inv_right)
  have hc := commute_reflection_sq hi
  have hb : Commute u (MulAut.conj r (s ^ 2)) :=
    commute_one_add hu ((hr.mul_right hc).mul_right hr.inv_right)
  have he : Z ^ 2 = MulAut.conj u (MulAut.conj r s) := by
    rw [hZ, ← map_pow, hs, map_mul, MulAut.mul_apply]
  have hS : Z ^ 2 = a * t * s := by
    have hrs : MulAut.conj r s = a * s := by
      simp only [a, MulAut.conj_apply, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [he, hrs, map_mul, conjugate_reflection hu hi, MulAut.conj_apply u a, ha.mul_inv_cancel,
      mul_assoc a t s]
  refine ⟨commute_one_add hu hr, ha, hb, commute_one_add hu hc, hS, ?_, ?_⟩
  · rw [he, ← map_pow, ← map_pow]
    exact hb.mul_inv_cancel
  · rw [hS, mul_inv_cancel_right]

/-- Combine the actual definitions of x and Z in `aux:YZ` with the row
`positive`. No commutation of t with U is assumed. -/
theorem yz_word (hu : (u : D) = 1 + (t : D)) (hi : MulAut.conj s t = t⁻¹)
    (hr : Commute t r) (hs : Y ^ 2 = s) (hZ : Z = MulAut.conj (u * r) Y)
    (pos : let a := r * (MulAut.conj s r)⁻¹
           let U := MulAut.conj Y (MulAut.conj r (s ^ 2))
           U ^ 2 * s ^ 2 * (a * s ^ 2) * MulAut.conj t U * MulAut.conj s a * s ^ 2 = 1) :
    WordRelation Y Z ∧
    Subsemigroup.closure ({Y, Z} : Set Dˣ) =
      (Subgroup.closure ({Y, Z} : Set Dˣ)).toSubmonoid.toSubsemigroup ∧
    Subsemigroup.closure ({Y, Z ^ 2} : Set Dˣ) =
      (Subgroup.closure ({Y, Z ^ 2} : Set Dˣ)).toSubmonoid.toSubsemigroup := by
  obtain ⟨_, _, _, _, hS, hβ, _⟩ := yz_identities hu hi hr hs hZ
  have ha := hr.mul_right (commute_reflected hi hr).inv_right
  have h := word_of_positive hs hS hβ rfl hi (commute_reflection_sq hi)
    (commute_reflected hi ha) pos
  exact ⟨h, h.closures⟩

end FreeCenter
