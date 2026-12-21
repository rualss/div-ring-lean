module

public import FreeCenter.Stable.Intertwine

/-! Detect the unique exponent by the action of the last nonzero
entry on V. Its kernel is transported isomorphically by the bottom
pivot entries of the column transformation and its inverse. See
`thm:ring`(c), lines 1443–1445. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Reduction

open Matrix

variable {R : Type*} [Ring R] {l m n : ℕ}



variable {k : Type v} [Field k] (T : Twins.{u} k)
theorem kernel_injection {a b : T.R} (hb : b ≠ 0) {r : ℕ} (hm : r < m) (hn : r < n)
    (h : Equivalent (normal a (r+1) m n) (normal b (r+1) m n)) :
    ∃ f : (T.operator b).ker →ₗ[T.Δᵐᵒᵖ] (T.operator a).ker, Function.Injective f := by
  obtain ⟨P,Q,he,hf⟩ := intertwining h
  let k : Fin n := ⟨r,hn⟩
  have hc : ∀ x ∈ (T.operator b).ker, T.operator (Q.val k k) x ∈ (T.operator a).ker := by
    intro x hx
    rw [LinearMap.mem_ker,← T.operator_mul,he.last hm hn,T.operator_mul,
      LinearMap.mem_ker.mp hx,map_zero]
  let f := (T.operator (Q.val k k)).restrict hc
  have hi (x : (T.operator b).ker) : T.operator ((Q⁻¹).val k k) (f x).val = x.val := by
    have hu := congrArg (fun A : Mat T.R n n => A k k • x.val) Q.inv_val
    change ((Q⁻¹).val * Q.val) k k • x.val = (1 : Mat T.R n n) k k • x.val at hu
    rw [Matrix.one_apply_eq,one_smul,Matrix.mul_apply,Finset.sum_smul,
      Finset.sum_eq_single_of_mem k (Finset.mem_univ _)] at hu
    · rw [mul_smul] at hu
      exact hu
    intro j _ hj
    have hne : j.val ≠ r := fun ha => hj (Fin.ext ha)
    rcases lt_or_gt_of_ne hne with hl | hl
    · rw [he.earlier hm hn j hl,mul_smul,mul_smul,
        show b • x.val = 0 from x.prop,smul_zero,smul_zero]
    rw [hf.later hm hn hb j hl,zero_mul,zero_smul]
  refine ⟨f,fun x y hxy => Subtype.ext ?_⟩
  rw [← hi x,← hi y,hxy]

theorem exponent_le (h : T.Rich) {r p q : ℕ} (hm : r < m) (hn : r < n)
    (he : Equivalent (normal (T.δ^p) (r+1) m n) (normal (T.δ^q) (r+1) m n)) :
    q ≤ p := by
  obtain ⟨hp,hp'⟩ := T.delta_power p
  obtain ⟨hq,hq'⟩ := T.delta_power q
  obtain ⟨f,hf⟩ := kernel_injection T hq hm hn he
  obtain ⟨_,h₁,h₂⟩ := T.operator_properties h.diff hp
  have := LinearMap.finrank_le_finrank_of_injective hf
  rwa [h₂,(T.operator_properties h.diff hq).2.2,hp',hq'] at this

theorem unique (h : T.Rich) {r p q : ℕ} (hr : 0 < r) (hm : r ≤ m) (hn : r ≤ n)
    (he : Equivalent (normal (T.δ^p) r m n) (normal (T.δ^q) r m n)) : p = q := by
  cases r with
  | zero => omega
  | succ r =>
    exact le_antisymm (exponent_le T h hm hn he.symm) (exponent_le T h hm hn he)

theorem normal_form (h : T.Rich) (ht : T.UnitTransitive)
    (A : Mat T.R m n) {r : ℕ} (hr : 0 < r) (ha : rank (A.map T.ofR) = r) :
    r ≤ m ∧ r ≤ n ∧ columnRank (A.map T.ofR) = r ∧
    ∃! q : ℕ, Equivalent A (normal (T.δ^q) r m n) := by
  obtain ⟨hm,hn,hc,q,hq⟩ := ranked T h ht A hr ha
  exact ⟨hm,hn,hc,q,hq,fun p hp => unique T h hr hm hn (hp.symm.trans hq)⟩

end Reduction
end
end FreeCenter
