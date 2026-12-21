module

public import FreeCenter.Alternating.Degree

/-! Reversal of alternating words. The two dimensions and both
Euclidean algorithms use exactly the same χ in `prop:division`. -/

@[expose] public section

namespace FreeCenter

open Amalgam MulOpposite

universe u v w

noncomputable section

namespace Alternating

variable {E : Type u} {R : Type v} [DivisionRing E] [Ring R] [Nontrivial R]
  (T : Alternating E R)

variable {n m : ℕ} {i : Bool} {x y : R}

/-- First side of a word of length n+1 ending on i. -/
def startSide : ℕ → Bool → Bool
  | 0,i => i
  | n+1,i => !(startSide n i)

theorem startSide_not (n i) : startSide n (!i) = !(startSide n i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [startSide, startSide, ih]

theorem startSide_invol (n i) : startSide n (startSide n i) = i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [startSide, startSide, startSide_not, Bool.not_not, ih]

omit [Nontrivial R] in
theorem prepend (n i) : T.word (n+1) i = T.s (startSide n i) * T.word n i := by
  induction n generalizing i with
  | zero => rw [word,word,word,one_mul,mul_one]; rfl
  | succ n ih =>
    rw [word,ih (!i),startSide_not,startSide, mul_assoc]
    rfl

omit [Nontrivial R] in
theorem reverse_word (n i) : op (T.word (n+1) i) = T.dual.word (n+1) (startSide n i) := by
  induction n generalizing i with
  | zero => simp only [word,one_mul]; rfl
  | succ n ih =>
    conv_rhs => rw [word]
    rw [T.prepend,op_mul,ih,startSide,Bool.not_not]
    rfl

omit [Nontrivial R] in
theorem rev_layer (hx : x ∈ T.layer n) : op x ∈ T.dual.layer n := by
  induction n generalizing x with
  | zero =>
    rw [layer_zero] at hx ⊢
    exact hx
  | succ n ih =>
    have he (j) (y) (h : y ∈ T.ending (n+1) j) : op y ∈ T.dual.layer (n+1) := by
      apply T.ending_induction (C := fun z => op z ∈ T.dual.layer (n+1)) _ _ _ _ h
      · intro a ha b hb
        have h₁ : op b ∈ T.dual.layer 1 := by
          simpa using T.dual.le_layer 1 j
            (T.dual.append (T.dual.one_layer 0) (y := op b) hb)
        rw [op_mul,add_comm]
        exact T.dual.mul_layer h₁ (ih ha)
      · rw [op_zero]; exact zero_mem _
      · intro a b ha hb; rw [op_add]; exact add_mem ha hb
      · intro a ha; rw [op_neg]; exact neg_mem ha
    obtain ⟨a,ha,b,hb,rfl⟩ := T.join false hx
    rw [op_add]
    exact add_mem (he _ _ ha) (he _ _ hb)

theorem rev_end (hx : x ∈ T.ending (n+1) i) :
    op x ∈ T.dual.ending (n+1) (startSide n i) := by
  obtain ⟨a,ha⟩ := T.peel_last hx
  have he := T.rev_layer ha
  rw [op_sub,op_mul,T.reverse_word] at he
  have hh : op (T.base a) * T.dual.word (n+1) (startSide n i) ∈
      T.dual.ending (n+1) (startSide n i) := by
    simpa only [zero_add] using! T.dual.mul_end (T.dual.base_layer 0 (op a))
      (T.dual.word_end n (startSide n i))
  simpa only [sub_add_cancel] using add_mem (T.dual.le_ending n _ he) hh

theorem rev_regular (h : T.Regular x n) : T.dual.Regular (op x) n := by
  refine ⟨T.rev_layer h.1,fun j hj => ?_⟩
  cases n with
  | zero =>
    rw [ending_zero,AddSubgroup.mem_bot] at hj
    exact h.ne (congrArg unop hj)
  | succ n =>
    let i := startSide n (!j)
    have hi : startSide n i = !j := startSide_invol ..
    obtain ⟨a,ha⟩ := T.peel (n+1) i x h.1
    have han : a ≠ 0 := by
      intro he
      rw [he,map_zero,mul_zero,sub_zero] at ha
      exact h.2 _ ha
    have he := T.rev_end ha
    rw [op_sub, op_mul,reverse_word,startSide_not,hi,Bool.not_not] at he
    have hh := sub_mem hj he
    rw [sub_sub_cancel] at hh
    have hr : T.dual.Regular (op (T.base a)) 0 := by
      refine ⟨T.dual.base_layer _ (op a),fun t => ?_⟩
      rw [ending_zero,AddSubgroup.mem_bot]
      exact (op_ne_zero_iff _).mpr (T.base_ne han)
    have := (T.dual.regular_word hr (n+1) (!j)).2
    rw [zero_add,Bool.not_not] at this
    exact this hh

theorem degree_left_unit (u : Rˣ) (hx : x ≠ 0) : T.degree (u*x) = T.degree x := by
  rw [T.degree_mul u.ne_zero hx,(T.unit_iff u.ne_zero).mp u.isUnit,zero_add]

theorem degree_dual (hx : x ≠ 0) : T.dual.degree (op x) = T.degree x := by
  obtain ⟨u,_,h⟩ := T.normalized hx
  have hr := T.dual.regular_degree (T.rev_regular h)
  rw [op_mul,T.dual.degree_mul ((op_ne_zero_iff _).mpr u.ne_zero) ((op_ne_zero_iff _).mpr hx),
    (T.dual.unit_iff ((op_ne_zero_iff _).mpr u.ne_zero)).mp u.isUnit.op, zero_add] at hr
  exact hr

theorem codim_both (hx : x ≠ 0) :
    T.FiniteCodim x ∧ T.dual.FiniteCodim (op x) ∧
    T.codim x = 2*T.degree x ∧ T.dual.codim (op x) = 2*T.degree x := by
  have hn := (op_ne_zero_iff _).mpr hx
  exact ⟨T.finite_codim hx,T.dual.finite_codim hn,T.even_codim hx,
    (T.dual.even_codim hn).trans (congrArg (2*·) (T.degree_dual hx))⟩

theorem left_euclidean (hx : x ≠ 0) (y : R) :
    ∃ q, y - q*x = 0 ∨ T.degree (y-q*x) < T.degree x := by
  obtain ⟨q,hq⟩ := T.dual.euclidean ((op_ne_zero_iff _).mpr hx) (op y)
  refine ⟨q.unop,or_iff_not_imp_left.mpr fun hn => ?_⟩
  rw [← T.degree_dual hn,← T.degree_dual hx]
  exact hq.resolve_left ((op_ne_zero_iff _).mpr hn)

end Alternating
end
end FreeCenter
