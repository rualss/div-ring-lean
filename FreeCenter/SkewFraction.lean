module

public import FreeCenter.LetterLength
public import FreeCenter.FractionExistence
public import FreeCenter.FreeField
public import Mathlib.Algebra.SkewPolynomial.Basic

/-! Skew indeterminates for `lem:conj` and `con:initial`.
The skew endomorphism need not be surjective. -/

@[expose] public section

namespace FreeCenter.Skew

open Multiplicative SkewPolynomial

noncomputable section

variable {D : Type*} [DivisionRing D]

/-- Supply Mathlib's monoid action for a specified ring endomorphism. -/
@[instance_reducible] def action (σ : D →+* D) : MulSemiringAction (Multiplicative ℕ) D where
  smul a x := (σ ^ a.toAdd) x
  one_smul x := rfl
  mul_smul a b x := by
    change (σ ^ (a*b).toAdd) x = _
    rw [toAdd_mul, pow_add]
    rfl
  smul_zero a := map_zero _
  smul_add a x y := map_add _ _ _
  smul_one a := map_one _
  smul_mul a x y := map_mul _ _ _

local notation "P" => SkewPolynomial D

@[elab_as_elim]
theorem induction {Q : P → Prop} (mon : ∀ n a, Q (monomial n a))
    (add : ∀ x y, Q x → Q y → Q (x+y)) (x : P) : Q x :=
  SkewMonoidAlgebra.induction_on' x (fun n a => mon n.toAdd a) add

def succExp (a : Multiplicative ℕ) : Multiplicative ℕ := ofAdd (a.toAdd + 1)

/-- Delete the last power of the skew variable. -/
def cut : P →+ P :=
  SkewMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.comapDomain.addMonoidHom (f := succExp)
      (by intro x y he; apply toAdd.injective; exact Nat.add_right_cancel (ofAdd.injective he))).comp
        SkewMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

theorem coeff_cut (p : P) (n : ℕ) : coeff (cut p) n = coeff p (n+1) := rfl

theorem cut_monomial (a : D) (n : ℕ) : cut (monomial (n+1) a) = monomial n a := by
  apply SkewPolynomial.ext
  intro i
  simp only [coeff_cut, coeff_monomial, Nat.succ.injEq]

theorem cut_C (a : D) : cut (C a) = 0 := by
  apply SkewPolynomial.ext
  simp [coeff_cut]

variable [MulSemiringAction (Multiplicative ℕ) D]

theorem cut_mul_X (p : P) : cut (p * X) = p := by
  induction p using induction with
  | mon n a => rw [monomial_mul_X, cut_monomial]
  | add p q hp hq => rw [add_mul, map_add, hp, hq]

theorem decompose (p : P) : p = C (coeff p 0) + cut p * X := by
  induction p using induction with
  | mon n a =>
    cases n with
    | zero => rw [monomial_zero_left, coeff_C_zero, cut_C, zero_mul, add_zero]
    | succ n => rw [coeff_monomial_succ, map_zero, zero_add, cut_monomial, monomial_mul_X]
  | add p q hp hq =>
    rw [coeff_add, C_add, map_add, add_mul, add_add_add_comm]
    exact congrArg₂ (· + ·) hp hq

theorem cut_error (p q : P) :
    p * cut q - cut (p*q) = -(cut (p * C (coeff q 0))) := by
  have he : cut (p*q) = cut (p * C (coeff q 0)) + p * cut q := by
    conv_lhs => rw [decompose q, mul_add, ← mul_assoc, map_add, cut_mul_X]
  rw [he, add_comm, sub_add_cancel_left]

def length : Length P where
  size p := (support p).sup Nat.succ
  zero := by rw [support_zero, Finset.sup_empty]; rfl
  pos p hp := by
    obtain ⟨n, hn⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hp)
    exact (Nat.succ_pos n).trans_le (Finset.le_sup (f := Nat.succ) hn)
  add p q := by
    apply Finset.sup_le
    intro n hn
    rcases Finset.mem_union.mp (support_add hn) with h | h
    · exact (Finset.le_sup (f := Nat.succ) h).trans (le_max_left _ _)
    · exact (Finset.le_sup (f := Nat.succ) h).trans (le_max_right _ _)

theorem cut_le (p : P) : length.size (cut p) ≤ length.size p := by
  apply Finset.sup_le
  intro n hn
  have he : n+1 ∈ support p := by
    rw [mem_support_iff, coeff_cut] at hn
    exact mem_support_iff.mpr hn
  exact (Nat.le_succ _).trans (Finset.le_sup (f := Nat.succ) he)

theorem cut_lt {p : P} (hp : p ≠ 0) : length.size (cut p) < length.size p := by
  apply (Finset.sup_lt_iff (length.pos _ hp)).mpr
  intro n hn
  have he : n+1 ∈ support p := by
    rw [mem_support_iff, coeff_cut] at hn
    exact mem_support_iff.mpr hn
  exact Finset.le_sup (f := Nat.succ) he

theorem cut_lowError : (length (D := D)).LowError cut := by
  intro p q hp
  rw [cut_error]
  change (support (-cut _)).sup Nat.succ < _
  rw [support_neg]
  apply (Finset.sup_lt_iff (length.pos _ hp)).mpr
  intro n hn
  have he : coeff (p * C (coeff q 0)) (n+1) ≠ 0 := by
    rwa [mem_support_iff, coeff_cut] at hn
  have hn' : n+1 ∈ support p := by
    apply mem_support_iff.mpr
    intro hz
    apply he
    have hc : coeff (p * C (coeff q 0)) (n+1) =
        coeff p (n+1) * (ofAdd (n+1)) • coeff q 0 :=
      SkewMonoidAlgebra.coeff_mul_single_one p (coeff q 0) (ofAdd (n+1))
    rw [hc, hz, zero_mul]
  exact Finset.le_sup (f := Nat.succ) hn'

/-- The weak algorithm for left-coefficient skew polynomials. -/
theorem rankSplit : RankSplit P := by
  apply length.rankSplit
  suffices ∀ (n : ℕ) (p : P), length.size p ≤ n → p ≠ 0 →
      ∃ f : P →+ P, IsUnit (f p) ∧ length.LowError f ∧ ∀ z, length.size (f z) ≤ length.size z by
    intro p hp
    obtain ⟨f, hf, he, _⟩ := this _ p le_rfl hp
    exact ⟨f, hf, he⟩
  intro n
  induction n with
  | zero =>
    intro p hn hp
    exact ((length.pos p hp).not_ge hn).elim
  | succ n ih =>
    intro p hn hp
    by_cases hz : cut p = 0
    · have he := decompose p
      rw [hz, zero_mul, add_zero] at he
      have ha : coeff p 0 ≠ 0 := fun h => hp (he.trans (by rw [h, map_zero]))
      have hu : IsUnit p := he.symm ▸ (isUnit_iff_ne_zero.mpr ha).map CRingHom
      refine ⟨AddMonoidHom.id P, hu, ?_, fun _ => le_rfl⟩
      intro a z ha
      change length.size (a*z - a*z) < _
      rw [sub_self, length.zero]
      exact length.pos _ ha
    obtain ⟨f, hf, hl, hs⟩ := ih (cut p) (Nat.le_of_lt_succ ((cut_lt hp).trans_le hn)) hz
    exact ⟨f.comp cut, hf, hl.comp cut_lowError hs, fun z => (hs _).trans (cut_le _)⟩

/-- The fraction division ring D(X;σ). -/
def model (D : Type*) [DivisionRing D] [MulSemiringAction (Multiplicative ℕ) D] :
    Fraction (SkewPolynomial D) := rankSplit.fraction

end
end FreeCenter.Skew
