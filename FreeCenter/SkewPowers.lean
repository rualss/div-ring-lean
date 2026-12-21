module

public import FreeCenter.SkewGrading
public import FreeCenter.OreField

/-! Skew transcendence, Laurent powers and Ore fractions of the skew
indeterminate used in `con:initial` and `aux:ring`. -/

@[expose] public section

namespace FreeCenter

variable {A D K : Type*} [DivisionRing A] [DivisionRing D] [DivisionRing K]

/-- A skew Laurent variable is left linearly independent in *all* its
integer powers. The coefficient map is specified, with no centrality
assumption. -/
def IndependentPowers (i : A →+* D) (x : D) : Prop :=
  ∀ (s : Finset ℤ) (p : ℤ → A), ∑ j ∈ s, i (p j) * x ^ j = 0 →
    ∀ j ∈ s, p j = 0

/-- An injective reindexing does not create relations. -/
theorem IndependentPowers.reindex {i : A →+* D} {x : D} (h : IndependentPowers i x)
    {ι : Type*} (e : ι → ℤ) (he : Function.Injective e)
    (s : Finset ι) (p : ι → A) (hz : ∑ j ∈ s, i (p j) * x ^ e j = 0) : ∀ j ∈ s, p j = 0 := by
  let q := Function.extend e p (fun _ => 0)
  have heq : ∑ z ∈ s.image e, i (q z) * x ^ z = 0 := by
    rw [Finset.sum_image (he.injOn)]
    simpa only [q, he.extend_apply] using hz
  exact fun j hj => (he.extend_apply p (fun _ => 0) j).symm.trans
    (h _ _ heq (e j) (Finset.mem_image_of_mem _ hj))

theorem IndependentPowers.nat {i : A →+* D} {x : D} (h : IndependentPowers i x)
    (s : Finset ℕ) (p : ℕ → A) (hz : ∑ j ∈ s, i (p j) * x ^ j = 0) : ∀ j ∈ s, p j = 0 :=
  h.reindex (fun n : ℕ => (n : ℤ)) Int.ofNat_injective s p (by simpa using hz)

theorem IndependentPowers.map {i : A →+* D} {x : D} (h : IndependentPowers i x)
    (j : D →+* K) : IndependentPowers (j.comp i) (j x) := by
  intro s p hp
  apply h
  apply j.injective
  simp only [map_sum, map_mul, map_zpow₀, map_zero]
  exact hp

theorem IndependentPowers.restrict {i : A →+* D} {x : D} (h : IndependentPowers i x)
    (j : K →+* A) : IndependentPowers (i.comp j) x := by
  intro s p hp z hz
  exact (map_eq_zero_iff j j.injective).mp (h s (j ∘ p) hp z hz)

namespace Skew

open Multiplicative SkewPolynomial

noncomputable section

variable [MulSemiringAction (Multiplicative ℕ) D]

local notation "P" => SkewPolynomial D
local notation "F" => Fraction.D (model D)

def embed (D : Type*) [DivisionRing D] [MulSemiringAction (Multiplicative ℕ) D] :
    D →+* (model D).D := (model D).of.comp CRingHom

def indeterminate (D : Type*) [DivisionRing D] [MulSemiringAction (Multiplicative ℕ) D] :
    (model D).Dˣ := Units.mk0 ((model D).of X)
      ((map_ne_zero_iff _ (model D).full.injective).mpr X_ne_zero)

theorem image_monomial (a : D) (n : ℕ) :
    (model D).of (monomial n a) = embed D a * (indeterminate D : F)^n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  rfl

theorem skew_rule (a : D) :
    (indeterminate D : F) * embed D a = embed D (φ a) * (indeterminate D : F) := by
  change (model D).of X * (model D).of (C a) = (model D).of (C (φ a)) * (model D).of X
  rw [← map_mul, X_commute, map_mul]

theorem skew_generates :
    Subfield.closure (insert (indeterminate D : F) (Set.range (embed D))) = ⊤ := by
  apply top_unique
  rw [← (model D).full.generates, Subfield.closure_le]
  rintro _ ⟨p, rfl⟩
  induction p using induction with
  | mon n a =>
    rw [image_monomial]
    exact mul_mem (Subfield.subset_closure (Or.inr ⟨_, rfl⟩))
      (pow_mem (Subfield.subset_closure (Set.mem_insert _ _)) _)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq

theorem independent :
    IndependentPowers (embed D) (indeterminate D : F) := by
  intro s p he j hj
  let m := s.sup Int.natAbs
  have hm (n : ℤ) (hn : n ∈ s) : 0 ≤ n + m := by
    have := Finset.le_sup (f := Int.natAbs) hn
    unfold m
    omega
  let u := fun n : ℤ => (n + m).toNat
  have h₀ : ∑ n ∈ s, monomial (u n) (p n) = 0 := by
    apply (model D).full.injective
    rw [map_sum, map_zero]
    conv_rhs => rw [← zero_mul ((indeterminate D : F) ^ m), ← he, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : (u n : ℤ) = n + m := Int.toNat_of_nonneg (hm n hn)
    rw [image_monomial, mul_assoc, ← zpow_natCast (indeterminate D : F) (u n),
      ← zpow_natCast (indeterminate D : F) m, hn', zpow_add₀ (indeterminate D).ne_zero]
  let c : P →+ D := AddMonoidHom.mk' (fun r => coeff r (u j)) (fun _ _ => coeff_add ..)
  have hz := congrArg c h₀
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem j hj] at hz
  · exact (show c (monomial (u j) (p j)) = p j by
      change coeff (monomial (u j) (p j)) (u j) = _; simp [coeff_monomial]).symm.trans hz
  · intro l hl hn
    change coeff (monomial (u l) (p l)) (u j) = _
    rw [coeff_monomial, ite_eq_right]
    have := hm j hj
    have := hm l hl
    unfold u
    omega

/-- The full fractions of one skew indeterminate are also ordinary
left Ore fractions. -/
theorem left_fractions : LeftFractions (model D).of := by
  have : NoZeroDivisors P := (model D).full.injective.noZeroDivisors _
    (map_zero _) (map_mul _)
  let _ := SkewGroup.oreSet (G := Multiplicative ℕ) (A := D)
  exact Ore.of_generated (model D).full.injective (model D).full.generates

/-- Polynomial evaluation into a ring with a specified skew relation. -/
def eval {W : Type*} [Ring W] (i : D →+* W) (x : W)
    (he : ∀ a, x * i a = i (φ a) * x) : P →+* W :=
  SkewMonoidAlgebra.liftNCRingHom i (powersHom W x) (by
    intro a n
    rw [powersHom_apply]
    have h (m : ℕ) : i (φ^[m] a) * x^m = x^m * i a := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', pow_succ', ← mul_assoc, ← he, mul_assoc, ih, mul_assoc]
    simpa only [φ_iterate_apply, ofAdd_toAdd] using h n.toAdd)

variable {W : Type*} [Ring W]

theorem eval_monomial (i : D →+* W) (x : W) (he : ∀ a, x * i a = i (φ a) * x) (n) (a : D) :
    eval i x he (monomial n a) = i a * x^n :=
  SkewMonoidAlgebra.liftNC_single i.toAddMonoidHom (powersHom W x) (ofAdd n) a

theorem eval_injective (i : D →+* W) (x : W) (he : ∀ a, x * i a = i (φ a) * x)
    (hi : ∀ s : Finset ℕ, ∀ b : ℕ → D, ∑ n ∈ s, i (b n) * x ^ n = 0 →
      ∀ n ∈ s, b n = 0) : Function.Injective (eval i x he) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h : ∑ n ∈ support p, i (coeff p n) * x ^ n = 0 := by
    have hu := sum_monomial p
    have ht := congrArg (eval i x he) hu
    rwa [sum_def, map_sum, hp, show (fun n => eval i x he (monomial n (coeff p n))) =
      (fun n => i (coeff p n) * x ^ n) from funext (fun n => eval_monomial ..)] at ht
  apply SkewPolynomial.ext
  intro n
  by_cases hn : n ∈ support p
  · exact hi _ _ h n hn
  · exact notMem_support_iff.mp hn

theorem extend_eval (i : D →+* K) (x : K) (he : ∀ a, x * i a = i (φ a) * x)
    (hi : ∀ s : Finset ℕ, ∀ b : ℕ → D, ∑ n ∈ s, i (b n) * x ^ n = 0 →
      ∀ n ∈ s, b n = 0) :
    ∃ f : F →+* K, (∀ a, f (embed D a) = i a) ∧ f (indeterminate D) = x := by
  have : NoZeroDivisors P := (model D).full.injective.noZeroDivisors _
    (map_zero _) (map_mul _)
  let _ := SkewGroup.oreSet (G := Multiplicative ℕ) (A := D)
  obtain ⟨f, hf, _⟩ := Ore.extend (left_fractions (D := D)) _ (eval_injective i x he hi)
  have he' (n a) : f ((model D).of (monomial n a)) = i a * x^n :=
    (DFunLike.congr_fun hf _).trans (eval_monomial ..)
  exact ⟨f, fun a => (he' 0 a).trans (by rw [pow_zero, mul_one]),
    (he' 1 1).trans (by rw [pow_one, map_one, one_mul])⟩

theorem hom_ext {f g : F →+* W} (hc : ∀ a, f (embed D a) = g (embed D a))
    (hx : f (indeterminate D) = g (indeterminate D)) : f = g := by
  apply RingHom.eq_of_eqOn_of_field_closure_eq_top skew_generates
  rintro _ (rfl | ⟨a, rfl⟩)
  · exact hx
  exact hc a

theorem commutes_indeterminate {a : D} (h : φ a = a) :
    Commute (indeterminate D : F) (embed D a) := by
  rw [Commute, SemiconjBy, skew_rule, h]

end
end Skew
end FreeCenter
