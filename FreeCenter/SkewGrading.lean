module

public import FreeCenter.SkewFraction
public import FreeCenter.GradingConstruction

/-! Skew adjunction equipped with the coefficient grading (`lem:conj`).
The new unit is even and conjugates the original ring by the specified
endomorphism. -/

@[expose] public section

namespace FreeCenter.Skew

open Multiplicative SkewPolynomial

noncomputable section

universe u

variable {D : Type u} [DivisionRing D]

local notation "P" => SkewPolynomial D

/-- Apply the odd projection coefficient by coefficient. -/
def projection (G : Grading D) : P →+ P :=
  AddMonoidHom.mk' (fun p => SkewPolynomial.sum p (fun n a => monomial n (G.proj a)))
    (fun p q => sum_add_index p q _ (by simp) (by simp))

theorem proj_monomial (G : Grading D) (n : ℕ) (a : D) :
    projection G (monomial n a) = monomial n (G.proj a) :=
  sum_monomial_index (h := fun n a => monomial n (G.proj a)) (by simp)

variable [MulSemiringAction (Multiplicative ℕ) D]

theorem proj_iterate (G : Grading D) (h : G.Preserves G φ) (n : ℕ) (a : D) :
    G.proj (φ^[n] a) = φ^[n] (G.proj a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]

theorem proj_product (G : Grading D) (h : G.Preserves G φ) (p q : P) :
    projection G (p*q) = (p - projection G p) * projection G q +
      projection G p * (q - projection G q) := by
  induction p using induction with
  | add p r hp hr =>
    rw [add_mul, map_add, hp, hr, map_add, ← sub_add_sub_comm, add_mul, add_mul, add_add_add_comm]
  | mon n a =>
    induction q using induction with
    | add q r hq hr =>
      rw [mul_add, map_add, hq, hr, map_add, ← sub_add_sub_comm, mul_add, mul_add, add_add_add_comm]
    | mon m b =>
      rw [monomial_mul_monomial, proj_monomial, proj_monomial, proj_monomial,
        ← monomial_sub, ← monomial_sub, monomial_mul_monomial, monomial_mul_monomial,
        G.mul, proj_iterate G h, φ_iterate_apply, φ_iterate_apply, φ_iterate_apply,
        smul_sub, map_add]

def grading (G : Grading D) (h : G.Preserves G φ) : Grading P where
  proj := projection G
  one := by
    rw [← monomial_zero_one, proj_monomial, G.one, map_zero]
  idem := by
    intro x
    induction x using induction with
    | mon n a => rw [proj_monomial, proj_monomial, G.idem]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
  mul := proj_product G h

theorem preserves_C (G : Grading D) (h : G.Preserves G φ) :
    G.Preserves (grading G h) CRingHom := fun a => proj_monomial _ 0 a

theorem even_X (G : Grading D) (h : G.Preserves G φ) : (grading G h).Even X := by
  change projection G (monomial 1 1) = 0
  rw [proj_monomial, G.one, map_zero]

theorem X_commute (a : D) : X * C a = C (φ a) * X := by
  rw [← monomial_zero_left, X_mul_monomial, C_mul_X_eq_monomial]

theorem central_C (a : D) (hc : ∀ b, a*b = b*a) (hs : φ a = a) (p : P) :
    C a * p = p * C a := by
  induction p using induction with
  | mon n b =>
    rw [C_mul_monomial, monomial_mul_C, Function.iterate_fixed hs, hc]
  | add p q hp hq => rw [mul_add, add_mul, hp, hq]

omit [MulSemiringAction (Multiplicative ℕ) D] in
/-- The extension step adjoining the even conjugating variable in
`lem:conj`. Every central element fixed by σ stays central. -/
theorem implement (σ : D →+* D) (G : Grading D) (hg : G.Preserves G σ) :
    ∃ (W : Type u) (_ : DivisionRing W) (H : Grading W) (i : D →+* W) (u : Wˣ),
      G.Preserves H i ∧ H.Even u ∧ (∀ a, ad u (i a) = i (σ a)) ∧
        ∀ a, (∀ b, a*b = b*a) → σ a = a → ∀ w, i a * w = w * i a := by
  let _ := action σ
  have he : (φ : D →+* D) = σ := by
    ext x
    change (σ ^ 1) x = σ x
    rw [pow_one]
  have h : G.Preserves G φ := he.symm ▸ hg
  let F := model D
  obtain ⟨H, hh⟩ := F.full.extend_grading (grading G h)
  let u := Units.mk0 (F.of X) ((map_ne_zero_iff _ F.full.injective).mpr X_ne_zero)
  refine ⟨F.D, F.ring, H, F.of.comp CRingHom, u, (preserves_C G h).comp hh,
    hh.even (even_X G h), ?_, ?_⟩
  · intro a
    rw [ad_eq_iff]
    change F.of X * F.of (C a) = F.of (C (σ a)) * F.of X
    rw [← map_mul, X_commute, he, map_mul]
  · intro a hc hs
    exact F.full.central (central_C a hc (by rwa [he]))

end
end FreeCenter.Skew
