module

public import FreeCenter.Stable.Blocks

/-! A least-degree nonzero pivot clears both the row and the
column. A second nonzero block forces the pivot to be a unit in a
simple ring. See `thm:ring`(c), lines 1439–1443. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Reduction

open Matrix

variable {R : Type*} [Ring R] {l m n : ℕ}



variable {k : Type v} [Field k] (T : Twins.{u} k)
theorem ideal_unit [IsSimpleRing R] [IsDedekindFiniteMonoid R] {a b : R} (hb : b ≠ 0)
    (h : ∀ t, ∃ q, t*b = a*q) : IsUnit a := by
  let I := TwoSidedIdeal.mk' {x : R | ∀ t, ∃ q, t*x = a*q}
    (fun t => ⟨0,by rw [mul_zero,mul_zero]⟩)
    (by
      intro x y hx hy t
      obtain ⟨p,hp⟩ := hx t
      obtain ⟨q,hq⟩ := hy t
      exact ⟨p+q,by rw [mul_add,mul_add,hp,hq]⟩)
    (by
      intro x hx t
      obtain ⟨p,hp⟩ := hx t
      exact ⟨-p,by rw [mul_neg,mul_neg,hp]⟩)
    (by intro x y hy t; rw [← mul_assoc]; exact hy _)
    (by
      intro x y hx t
      obtain ⟨p,hp⟩ := hx t
      exact ⟨p*y,by rw [← mul_assoc,hp,mul_assoc]⟩)
  have hm : b ∈ I := by unfold I; rw [TwoSidedIdeal.mem_mk']; exact h
  have he := IsSimpleRing.one_mem_of_ne_zero_mem I hb hm
  unfold I at he
  rw [TwoSidedIdeal.mem_mk'] at he
  change ∀ t : R, ∃ q, t*1 = a*q at he
  obtain ⟨q,hq⟩ := he 1
  exact IsUnit.of_mul_eq_one _ (hq.symm.trans (one_mul _))

def Least (A : Mat T.R (m+1) (n+1)) :=
  A 0 0 ≠ 0 ∧ ∀ B, Equivalent A B → ∀ i j, B i j ≠ 0 →
    T.alt.degree (A 0 0) ≤ T.alt.degree (B i j)

theorem nonzero_entry {A : Mat R m n} (h : A ≠ 0) : ∃ i j, A i j ≠ 0 := by
  by_contra! h'
  exact h (Matrix.ext h')

theorem least_exists {A : Mat T.R (m+1) (n+1)} (h : A ≠ 0) :
    ∃ B, Equivalent A B ∧ Least T B := by
  classical
  let P (d : ℕ) := ∃ B, Equivalent A B ∧ B 0 0 ≠ 0 ∧ T.alt.degree (B 0 0) = d
  have hex : ∃ d, P d := by
    obtain ⟨i,j,hij⟩ := nonzero_entry h
    obtain ⟨B,hB,e⟩ := Equivalent.move A 0 i 0 j
    exact ⟨_,B,hB,e.symm ▸ hij,rfl⟩
  obtain ⟨B,hB,hb,hd⟩ := Nat.find_spec hex
  refine ⟨B,hB,hb,?_⟩
  intro C hc i j hn
  obtain ⟨D,hD,he⟩ := Equivalent.move C 0 i 0 j
  rw [hd]
  exact Nat.find_min' hex ⟨D,(hB.trans hc).trans hD,he.symm ▸ hn,congrArg _ he⟩

variable {T} {A : Mat T.R (m+1) (n+1)}

theorem Least.right (h : Least T A) (j : Fin n) : ∃ q, A 0 j.succ = A 0 0 * q := by
  obtain ⟨q,hq⟩ := T.alt.euclidean h.1 (A 0 j.succ)
  let a := fun _ : Fin n => -q
  have he : (A*(upper a).val) 0 j.succ = A 0 j.succ - A 0 0*q := by
    rw [upper_succ,mul_neg,sub_eq_add_neg]
  refine ⟨q,sub_eq_zero.mp ?_⟩
  by_contra hz
  have hi := h.2 _ (Equivalent.right _ (upper a)) 0 j.succ (he.symm ▸ hz)
  rw [he] at hi
  exact hi.not_gt (hq.resolve_left hz)

theorem Least.left (h : Least T A) (i : Fin m) : ∃ q, A i.succ 0 = q * A 0 0 := by
  obtain ⟨q,hq⟩ := T.alt.left_euclidean h.1 (A i.succ 0)
  let a := fun _ : Fin m => -q
  have he : ((lower a).val*A) i.succ 0 = A i.succ 0 - q*A 0 0 := by
    rw [lower_succ,neg_mul,sub_eq_add_neg]
  refine ⟨q,sub_eq_zero.mp ?_⟩
  by_contra hz
  have hi := h.2 _ (Equivalent.left _ (lower a)) i.succ 0 (he.symm ▸ hz)
  rw [he] at hi
  exact hi.not_gt (hq.resolve_left hz)

theorem Least.transfer (h : Least T A) {B} (he : Equivalent A B)
    (ha : B 0 0 = A 0 0) : Least T B := by
  unfold Least
  rw [ha]
  exact ⟨h.1,fun C hc => h.2 _ (he.trans hc)⟩

theorem Least.clear (h : Least T A) :
    ∃ B : Mat T.R m n, Equivalent A (block (A 0 0) B) := by
  choose x hx using h.left
  choose y hy using h.right
  let C := (lower (-x)).val * A * (upper (-y)).val
  let B : Mat T.R m n := Matrix.of fun i j => C i.succ j.succ
  have he : C = block (A 0 0) B := by
    unfold C
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · rw [head,upper_zero,lower_zero]
    · rw [head_right,upper_succ,lower_zero,lower_zero,hy,
        Pi.neg_apply,mul_neg,add_neg_cancel]
    · rw [head_below,upper_zero,lower_succ,hx,Pi.neg_apply,
        neg_mul,add_neg_cancel]
    · rw [tail]; rfl
  exact ⟨B,lower (-x),upper (-y),he⟩

theorem Least.unit (h : Least T A) (hr : T.Rich) {a B} (he : A = block a B) (hb : B ≠ 0) :
    IsUnit a := by
  subst A
  have := T.simple_ring hr.diff
  obtain ⟨i,j,hij⟩ := nonzero_entry hb
  apply ideal_unit hij
  intro t
  let P := upper (Pi.single i t)
  have hf : (P.val * block a B) 0 0 = a := by simp [P,add_head]
  obtain ⟨q,hq⟩ := (h.transfer (Equivalent.left _ P) hf).right j
  rw [hf] at hq
  exact ⟨q,by simpa [P,add_head] using hq⟩


variable (T)

theorem reduce_nonzero (h : T.Rich) (ht : T.UnitTransitive)
    {A : Mat T.R m n} (ha : A ≠ 0) :
    ∃ r q : ℕ, 0 < r ∧ r ≤ m ∧ r ≤ n ∧ Equivalent A (normal (T.δ^q) r m n) := by
  induction m generalizing n with
  | zero =>
    obtain ⟨i,_,_⟩ := nonzero_entry ha
    exact Fin.elim0 i
  | succ m ih =>
    cases n with
    | zero =>
      obtain ⟨_,j,_⟩ := nonzero_entry ha
      exact Fin.elim0 j
    | succ n =>
      obtain ⟨B,hB,hl⟩ := least_exists T ha
      obtain ⟨C,hC⟩ := hl.clear
      have hh := hB.trans hC
      by_cases hc : C = 0
      · subst C
        obtain ⟨u,v,he⟩ := T.scalar_normal h ht hl.1
        refine ⟨1,T.alt.degree (B 0 0),by omega,by omega,by omega,?_⟩
        rw [← single_normal]
        exact hh.trans ((Equivalent.refl _).block u v he)
      have hu := (hl.transfer hC rfl).unit h rfl hc
      obtain ⟨r,q,hp,hm,hn,hr⟩ := ih hc
      refine ⟨r+1,q,by omega,by omega,by omega,?_⟩
      rw [← block_normal,ite_eq_right hp.ne']
      exact hh.trans (hr.block (hu.unit)⁻¹ 1 (by
        rw [Units.val_one,mul_one]; exact hu.unit.inv_val))

end Reduction
end
end FreeCenter
