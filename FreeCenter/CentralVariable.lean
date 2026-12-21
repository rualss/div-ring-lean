module

public import FreeCenter.SkewPowers
public import FreeCenter.Conjugator

/-! The central odd indeterminate J of `con:initial`, and the
automorphism J ↦ −J⁻¹ in arbitrary characteristic. -/

@[expose] public section

namespace FreeCenter

universe u

variable {D : Type u} [DivisionRing D]

theorem Grading.Odd.neg {G : Grading D} {x : D} (h : G.Odd x) : G.Odd (-x) := by
  rw [Grading.Odd, map_neg, h]

theorem Grading.preserves_of_generates {E : Type*} [DivisionRing E]
    {G : Grading D} {H : Grading E} {i : D →+* E} {X : Set D} (hx : Subfield.closure X = ⊤)
    (he : ∀ a ∈ X, H.proj (i a) = i (G.proj a)) : G.Preserves H i := by
  intro x
  have ht : x ∈ Subfield.closure X := by rw [hx]; exact Subfield.mem_top _
  induction ht using Subfield.closure_induction with
  | mem a ha => exact he _ ha
  | one => rw [map_one, H.one, G.one, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, map_add G.proj, map_add]
  | neg a _ ha => rw [map_neg, map_neg, ha, map_neg G.proj, map_neg]
  | mul a b _ _ ha hb =>
    rw [map_mul, G.mul, H.mul, ha, hb, map_add, map_mul, map_mul, map_sub, map_sub]
  | inv a _ ha =>
    simp only [map_inv₀, H.proj_inv, G.proj_inv, Grading.sign_apply, ha, map_mul, map_neg, map_sub]

namespace Skew

open Multiplicative SkewPolynomial

noncomputable section

variable [MulSemiringAction (Multiplicative ℕ) D]
local notation "P" => SkewPolynomial D
local notation "F" => Fraction.D (model D)
local notation "J" => (indeterminate D : F)

/-- When φ is the identity, the variable is central throughout the
fraction division ring. -/
theorem variable_central (hid : ∀ a : D, φ a = a) (x : F) : J * x = x * J := by
  apply (model D).full.central (a := X) _ x
  intro p
  induction p using induction with
  | mon n a => rw [X_mul_monomial, hid, monomial_mul_X]
  | add p q hp hq => rw [mul_add, add_mul, hp, hq]

/-- The grading with only the variable odd. -/
theorem central_grading (hid : ∀ a : D, φ a = a) :
    ∃ G : Grading F, (∀ a, G.Even (embed D a)) ∧ G.Odd J := by
  let c : D →+* P := CRingHom
  let f := (Grading.trivial D).encode c
  let y := tri (-(X : P)) X X
  have hc (a) : f a = tri (C a) 0 (C a) := by
    change tri (c ((Grading.trivial D).sign a)) (c 0) (c a) = _
    rw [map_zero, Grading.sign_apply, show (Grading.trivial D).proj a = 0 from rfl, sub_zero, sub_zero]
    rfl
  have hy (a) : y * f a = f (φ a) * y := by
    rw [hid, hc]
    unfold y
    rw [tri_mul, tri_mul, mul_zero, zero_mul, zero_add, add_zero, neg_mul,
      mul_neg, X_commute, hid]
  let r := eval f y hy
  have hC (a) : Grading.IsEven r (C a) := by
    have := eval_monomial f y hy 0 a
    rw [pow_zero, mul_one, hc] at this
    exact this
  have hX : Grading.IsOdd r X := by
    have := eval_monomial f y hy 1 1
    rw [map_one f, one_mul, pow_one] at this
    exact this
  have hs (p) : Grading.Splits r p := by
    induction p using induction with
    | mon n a =>
      induction n with
      | zero => exact (hC a).splits
      | succ n ih => rw [← monomial_mul_X]; exact ih.mul hX.splits
    | add p q hp hq => exact hp.add hq
  obtain ⟨G, hg⟩ := (model D).full.extend_grading (Grading.ofSplits r hs)
  exact ⟨G, fun a => hg.even (show (Grading.ofSplits r hs).Even (C a) from
    Grading.read_tri r (hC a)), hg.odd (show (Grading.ofSplits r hs).Odd X from
    Grading.read_tri r hX)⟩

theorem central_substitution (hid : ∀ a : D, φ a = a) (σ : D ≃+* D) :
    ∃ f : F →+* F, (∀ a, f (embed D a) = embed D (σ a)) ∧ f J = -J⁻¹ := by
  let g := (embed D).comp σ.toRingHom
  have he (a : D) : -J⁻¹ * g a = g (φ a) * -J⁻¹ := by
    rw [hid, neg_mul, mul_neg]
    exact congrArg Neg.neg ((show Commute J (g a) from variable_central hid _).inv_left₀.eq)
  apply extend_eval g (-J⁻¹) he
  intro s b hz n hn
  let e (l : ℕ) := -(l : ℤ)
  have hi : Function.Injective e := fun _ _ h => Int.ofNat_injective (neg_injective h)
  let t (j : ℕ) := σ (b j) * (-1)^j
  have ht : ∑ l ∈ s, embed D (t l) * J ^ e l = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) hz
    change embed D (σ (b l) * (-1)^l) * J ^ (-(l : ℤ)) = embed D (σ (b l)) * (-J⁻¹)^l
    rw [map_mul, map_pow, map_neg, map_one, zpow_neg, zpow_natCast, neg_pow (J⁻¹), inv_pow, mul_assoc]
  have h₀ := independent.reindex e hi s t ht n hn
  have h₁ := (mul_eq_zero.mp h₀).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  exact σ.injective (h₁.trans (map_zero _).symm)

theorem central_automorphism (hid : ∀ a : D, φ a = a) (σ : D ≃+* D) :
    ∃ f : F ≃+* F, (∀ a, f (embed D a) = embed D (σ a)) ∧ f J = -J⁻¹ := by
  obtain ⟨f, hf, he⟩ := central_substitution hid σ
  obtain ⟨g, hg, hd⟩ := central_substitution hid σ.symm
  have h₁ : f.comp g = RingHom.id _ := by
    apply hom_ext
    · intro a; rw [RingHom.comp_apply, hg, hf, RingEquiv.apply_symm_apply]; rfl
    · rw [RingHom.comp_apply, hd, map_neg, map_inv₀, he, inv_neg, inv_inv, neg_neg]; rfl
  have h₂ : g.comp f = RingHom.id _ := by
    apply hom_ext
    · intro a; rw [RingHom.comp_apply, hf, hg, RingEquiv.symm_apply_apply]; rfl
    · rw [RingHom.comp_apply, he, map_neg, map_inv₀, hd, inv_neg, inv_inv, neg_neg]; rfl
  exact ⟨RingEquiv.ofRingHom f g h₁ h₂, hf, he⟩

section Adjoin

variable {k : Type*} [Field k] [Algebra k D]

/-- Supply the central k-structure in a skew adjunction. -/
theorem central_scalars
    (h : ∀ a : k, φ (algebraMap k D a) = algebraMap k D a) :
    CentralOver k (embed D) := fun c =>
  (model D).full.central (central_C _ (Algebra.commutes c) (h c))

omit [MulSemiringAction (Multiplicative ℕ) D] in
/-- The extension E(J) of `con:initial`, including the lifted
automorphism, the parity of J and all rational generation data. -/
theorem adjoin_central (ρ : D ≃ₐ[k] D) :
    ∃ (L : Type u) (_ : DivisionRing L) (_ : Algebra k L) (i : D →ₐ[k] L)
      (z : Lˣ) (G : Grading L) (σ : L ≃ₐ[k] L),
      IndependentPowers i.toRingHom (z : L) ∧
      Subfield.closure (insert (z : L) (Set.range i)) = ⊤ ∧ (∀ x : L, (z : L) * x = x * z) ∧
      (∀ a, G.Even (i a)) ∧ G.Odd z ∧ G.Preserves G σ.toRingEquiv.toRingHom ∧
      (∀ a, σ (i a) = i (ρ a)) ∧ σ z = -(z : L)⁻¹ := by
  let _ := action (RingHom.id D)
  have hid (a : D) : φ a = a := by
    change ((RingHom.id D)^1) a = _
    rw [pow_one]; rfl
  obtain ⟨_, i, hi⟩ := (central_scalars (D := D) (k := k) (fun _ => hid _)).asAlgebra
  have he (a) : i a = embed D a := DFunLike.congr_fun hi _
  obtain ⟨G, hG, hz⟩ := central_grading hid
  obtain ⟨σ, hc, hJ⟩ := central_automorphism hid ρ.toRingEquiv
  have hσ (a) : σ (i a) = i (ρ a) := by rw [he, hc, he]; rfl
  let e : (model D).D ≃ₐ[k] (model D).D :=
    { σ with
      map_smul' := fun c x => by
        change σ (c • x) = c • σ x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← i.commutes, hσ, ρ.commutes] }
  have hg : Subfield.closure (insert (indeterminate D : (model D).D) (Set.range i)) = ⊤ := by
    rw [show (i : D → (model D).D) = embed D from funext he]
    exact skew_generates
  refine ⟨_, inferInstance, inferInstance, i, indeterminate D, G, e, by rw [hi]; exact independent,
    hg, variable_central hid, fun a => by rw [he]; exact hG a, hz, ?_, hσ, hJ⟩
  apply Grading.preserves_of_generates hg
  rintro _ (rfl | ⟨a, rfl⟩)
  · change G.proj (σ _) = σ (G.proj _)
    rw [hz, hJ]
    exact hz.inv.neg
  · change G.proj (σ (i a)) = σ (G.proj (i a))
    rw [hσ, he, he, hG, hG, map_zero]

omit [MulSemiringAction (Multiplicative ℕ) D] in
/-- Adjoin the even skew variable α of `con:initial` with its exact
action and skew transcendence. -/
theorem adjoin_even (ρ : D ≃ₐ[k] D) (G : Grading D)
    (h : G.Preserves G ρ.toRingEquiv.toRingHom) :
    ∃ (L : Type u) (_ : DivisionRing L) (_ : Algebra k L) (i : D →ₐ[k] L)
      (a : Lˣ) (H : Grading L), IndependentPowers i.toRingHom (a : L) ∧
      Subfield.closure (insert (a : L) (Set.range i)) = ⊤ ∧ G.Preserves H i.toRingHom ∧
      H.Even a ∧ ∀ x, ad a (i x) = i (ρ x) := by
  let _ := action ρ.toRingEquiv.toRingHom
  have he : (φ : D →+* D) = ρ.toRingEquiv.toRingHom := by
    ext x
    change (ρ.toRingEquiv.toRingHom ^ 1) x = _
    rw [pow_one]
  have hg : G.Preserves G φ := he.symm ▸ h
  obtain ⟨_, i, hi⟩ := (central_scalars (D := D) (k := k)
    (fun c => by rw [he]; exact ρ.commutes c)).asAlgebra
  obtain ⟨H, hl⟩ := (model D).full.extend_grading (grading G hg)
  have hc : G.Preserves H (embed D) := (preserves_C G hg).comp hl
  have hi' (x) : i x = embed D x := DFunLike.congr_fun hi _
  refine ⟨_, inferInstance, inferInstance, i, indeterminate D, H, by rw [hi]; exact independent,
    ?_, by rw [hi]; exact hc, hl.even (even_X G hg), ?_⟩
  · rw [show (i : D → (model D).D) = embed D from funext hi']
    exact skew_generates
  · intro x
    rw [hi', hi', ad_eq_iff, skew_rule, he]
    rfl

end Adjoin

end
end Skew
end FreeCenter
