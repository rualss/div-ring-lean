module

public import FreeCenter.Universal
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.SimpleRing.Basic

/-! Extension of noncommutative derivations as used in `base:derivation`
and `lem:grading`. We also handle a twist by an automorphism so that the
odd projection can be extended in all characteristics at once. -/

@[expose] public section

namespace FreeCenter

open Matrix

variable {R S D : Type*} [Ring R] [Ring S] [DivisionRing D]

/-- Upper triangular two by two matrix, with ordered entries. -/
def tri (a b c : S) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) S :=
  fromBlocks (cell a) (cell b) 0 (cell c)

theorem tri_mul (a b c x y z : S) :
    tri a b c * tri x y z = tri (a * x) (a * y + b * z) (c * z) := by
  simp only [tri, fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
    map_mul, map_add]

theorem tri_add (a b c x y z : S) :
    tri a b c + tri x y z = tri (a + x) (b + y) (c + z) := by
  simp only [tri, fromBlocks_add, map_add, add_zero]

theorem tri_neg (a b c : S) : -tri a b c = tri (-a) (-b) (-c) := by
  simp only [tri, fromBlocks_neg, map_neg, neg_zero]

theorem tri_one : tri (1 : S) 0 1 = 1 := by
  rw [tri, map_one, map_zero, fromBlocks_one]

theorem tri_zero : tri (0 : S) 0 0 = 0 := by
  rw [tri, map_zero, fromBlocks_zero]

theorem tri_middle {a b c x y z : S} (h : tri a b c = tri x y z) : b = y := by
  exact congrArg (fun M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) S =>
    M (Sum.inl ()) (Sum.inr ())) h

/-- Block substitution from `rem:full` for triangular matrices. After
reindexing, the two diagonal blocks are the original scalar substitutions. -/
theorem tri_inverts {f g : R →+* S} (hf : InvertsFull f) (hg : InvertsFull g)
    (d : R → S) (j : R →+* Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) S)
    (he : ∀ a, j a = tri (f a) (d a) (g a)) : InvertsFull j := by
  intro n _ _ A hA
  let e : n × (Unit ⊕ Unit) ≃ n ⊕ n :=
    (Equiv.prodSumDistrib n Unit Unit).trans
      (Equiv.sumCongr (Equiv.prodUnique n Unit) (Equiv.prodUnique n Unit))
  let M := Matrix.comp n n _ _ S (A.map j)
  have h : reindexRingEquiv S e M = fromBlocks (A.map f) (A.map d) 0 (A.map g) := by
    ext (a | a) (b | b) <;>
      simp only [M, coe_reindexRingEquiv, reindex_apply, submatrix_apply, comp_apply, map_apply, he]
      <;> rfl
  rw [← isUnit_comp_iff, ← isUnit_map_iff (reindexRingEquiv S e), h]
  exact unit_upper (hf n A hA) _ (hg n A hA)

variable {i : R →+* D}

/-- An automorphism of the original ring respects the full matrices. -/
theorem InvertsFull.comp_equiv (h : InvertsFull i) (σ : R ≃+* R) :
    InvertsFull (i.comp σ.toRingHom) :=
  fun n _ _ A hA => h n (A.map σ) (hA.map_equiv σ)

/-- A skew derivation defines an upper triangular representation. -/
def triHom (i : R →+* D) (σ : R ≃+* R) (d : R →+ R) (h₁ : d 1 = 0)
    (hm : ∀ x y, d (x * y) = σ x * d y + d x * y) :
    R →+* Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) D where
  toFun x := tri (i (σ x)) (i (d x)) (i x)
  map_zero' := by simp only [map_zero, tri_zero]
  map_one' := by simp only [map_one, h₁, map_zero, tri_one]
  map_add' x y := by simp only [map_add, tri_add]
  map_mul' x y := by simp only [map_mul, hm, map_add, tri_mul]

/-- The extension of a triangular representation still has the prescribed
diagonal. The argument on inverses uses only division in D. -/
private theorem tri_shape (h : FullFraction i) (τ : D →+* D)
    (F : D →+* Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) D)
    (hr : ∀ a, ∃ b, F (i a) = tri (τ (i a)) b (i a))
    (x : D) : ∃ y, F x = tri (τ x) y x := by
  have hx : x ∈ Subfield.closure (Set.range i) := by rw [h.generates]; exact Subfield.mem_top _
  induction hx using Subfield.closure_induction with
  | mem a ha => obtain ⟨b, rfl⟩ := ha; exact hr b
  | one => exact ⟨0, by rw [map_one, map_one, tri_one]⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [map_add, hc, hd, tri_add, map_add]⟩
  | neg a _ ha =>
    obtain ⟨c, hc⟩ := ha
    exact ⟨-c, by rw [map_neg, hc, tri_neg, map_neg]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨τ a * d + c * b, by rw [map_mul, hc, hd, tri_mul, map_mul]⟩
  | inv a _ ha =>
    by_cases hn : a = 0
    · exact ⟨0, by rw [hn, inv_zero, map_zero, map_zero, tri_zero]⟩
    obtain ⟨c, hc⟩ := ha
    refine ⟨-((τ a)⁻¹ * (c * a⁻¹)), ?_⟩
    apply ((isUnit_iff_ne_zero.mpr hn).map F).mul_left_cancel
    rw [← map_mul, mul_inv_cancel₀ hn, map_one, hc, tri_mul, ← map_mul, mul_inv_cancel₀ hn,
      map_one, mul_neg, mul_inv_cancel_left₀ ((map_ne_zero_iff τ τ.injective).mpr hn),
      neg_add_cancel, tri_one]

/-- Extend a σ-derivation and its twisting automorphism simultaneously.
In particular, no commutativity of R or D is assumed. -/
theorem FullFraction.extend_twisted (h : FullFraction i) (σ : R ≃+* R) (d : R →+ R)
    (h₁ : d 1 = 0) (hm : ∀ x y, d (x * y) = σ x * d y + d x * y) :
    ∃ (τ : D →+* D) (δ : D →+ D),
      (∀ a, τ (i a) = i (σ a)) ∧ (∀ a, δ (i a) = i (d a)) ∧
      δ 1 = 0 ∧ ∀ x y, δ (x * y) = τ x * δ y + δ x * y := by
  have ht := h.inverts.comp_equiv σ
  obtain ⟨τ, hτ⟩ := (h.exists_extension_iff _).mpr ht
  have he (a) : τ (i a) = i (σ a) := DFunLike.congr_fun hτ a
  let j := triHom i σ d h₁ hm
  have hj : InvertsFull j := tri_inverts ht h.inverts (i ∘ d) j (fun _ => rfl)
  obtain ⟨F, hF, _⟩ := (h.extension_iff j).mpr hj
  have hr (a) : F (i a) = tri (τ (i a)) (i (d a)) (i a) := by
    rw [he]
    exact DFunLike.congr_fun hF a
  choose p hp using tri_shape h τ F (fun a => ⟨_, hr a⟩)
  let δ : D →+ D := AddMonoidHom.mk' p (by
    intro x y
    apply tri_middle (a := τ (x + y)) (c := x + y) (x := τ x + τ y) (z := x + y)
    rw [← hp, ← tri_add, ← hp, ← hp, map_add])
  refine ⟨τ, δ, he, fun a => tri_middle ((hp _).symm.trans (hr a)), ?_, ?_⟩
  · exact tri_middle ((hp 1).symm.trans ((map_one F).trans tri_one.symm))
  · intro x y
    exact tri_middle ((hp _).symm.trans ((map_mul F x y).trans
      (by rw [hp x, hp y, tri_mul] : F x * F y = tri (τ x * τ y) (τ x * p y + p x * y) (x * y))))

/-- Extension of ordinary derivations (`base:derivation`, lines 321–325).
This includes the characteristic-two case without any hypothesis on 2. -/
theorem FullFraction.extend_derivation (h : FullFraction i) (d : R →+ R)
    (hm : ∀ x y, d (x * y) = x * d y + d x * y) :
    ∃ δ : D →+ D, (∀ a, δ (i a) = i (d a)) ∧ ∀ x y, δ (x * y) = x * δ y + δ x * y := by
  have h₁ : d 1 = 0 := by
    have e := hm 1 1
    rw [one_mul, one_mul, mul_one] at e
    exact add_left_cancel ((add_zero (d 1)).trans e) |>.symm
  obtain ⟨τ, δ, hτ, hd, _, hmul⟩ := h.extend_twisted (RingEquiv.refl R) d h₁ hm
  have he : τ = RingHom.id D := h.hom_ext (RingHom.ext hτ)
  subst τ
  exact ⟨δ, hd, hmul⟩

/-- A useful uniqueness principle for twisted derivations. It suffices to
have the product rule when the first argument is already in the kernel. -/
theorem FullFraction.vanish (h : FullFraction i) (d : D →+ D) (τ : D →+* D)
    (hi : ∀ a, d (i a) = 0)
    (hm : ∀ x y, d x = 0 → d (x * y) = τ x * d y) (x : D) : d x = 0 := by
  have h₁ : d 1 = 0 := by simpa only [map_one] using hi 1
  have hx : x ∈ Subfield.closure (Set.range i) := by rw [h.generates]; exact Subfield.mem_top _
  induction hx using Subfield.closure_induction with
  | mem a ha => obtain ⟨b, rfl⟩ := ha; exact hi b
  | one => exact h₁
  | add a b _ _ ha hb => rw [map_add, ha, hb, zero_add]
  | neg a _ ha => rw [map_neg, ha, neg_zero]
  | inv a _ ha =>
    by_cases hn : a = 0
    · rw [hn, inv_zero, map_zero]
    have he := hm a a⁻¹ ha
    rw [mul_inv_cancel₀ hn, h₁] at he
    exact (mul_eq_zero.mp he.symm).resolve_left ((map_ne_zero_iff τ τ.injective).mpr hn)
  | mul a b _ _ ha hb => rw [hm a b ha, hb, mul_zero]

/-- Uniqueness in `base:derivation`. -/
theorem FullFraction.derivation_ext (h : FullFraction i) {d e : D →+ D}
    (hd : ∀ x y, d (x * y) = x * d y + d x * y)
    (he : ∀ x y, e (x * y) = x * e y + e x * y)
    (hi : ∀ a, d (i a) = e (i a)) : d = e := by
  have hmul (x y) (hx : (d - e) x = 0) : (d - e) (x * y) = RingHom.id D x * (d - e) y := by
    change d x - e x = 0 at hx
    change d _ - e _ = x * (d y - e y)
    rw [hd, he, sub_eq_zero.mp hx, add_sub_add_right_eq_sub, mul_sub]
  exact AddMonoidHom.ext fun x => sub_eq_zero.mp (h.vanish (d - e) (RingHom.id D)
    (fun a => sub_eq_zero.mpr (hi a)) hmul x)

end FreeCenter
