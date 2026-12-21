module

public import FreeCenter.Module.Fixed

/-! Skew polynomial multiples and removal of one t−1 factor
using `prop:limit`(c), for `prop:module`, lines 861–873. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open MulOpposite

def evalPoly (n : ℕ) (p : ℕ → T.E) : T.R :=
  ∑ j ∈ Finset.range (n+1), T.i (p j) * (T.t : T.R)^j

theorem poly_zero (p : ℕ → T.E) : T.evalPoly 0 p = T.i (p 0) := by
  simp [evalPoly]

theorem poly_succ (n : ℕ) (p : ℕ → T.E) :
    T.evalPoly (n+1) p = T.evalPoly n p + T.i (p (n+1))*(T.t : T.R)^(n+1) :=
  Finset.sum_range_succ _ _

theorem poly_shift (n : ℕ) (p : ℕ → T.E) (h : p 0 = 0) :
    T.evalPoly (n+1) p = T.evalPoly n (fun j => p (j+1)) * (T.t : T.R) := by
  unfold evalPoly
  rw [Finset.sum_range_succ',h,map_zero,zero_mul,add_zero,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ,← mul_assoc]

theorem exchange_pow (m : ℕ) (a : T.E) :
    (T.t : T.R)^m * T.i a = T.i ((T.σ ^ m) a) * (T.t : T.R)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,AlgEquiv.one_apply,one_mul,mul_one]
  | succ m ih =>
    rw [pow_succ',mul_assoc,ih,← mul_assoc,T.exchange_t,pow_succ',AlgEquiv.mul_apply,
      mul_assoc]

theorem eval_coeff (n : ℕ) (p : ℕ → T.E) (a : T.E) :
    T.evalPoly n p * T.i a = T.evalPoly n (fun j => p j * (T.σ ^ j) a) := by
  unfold evalPoly
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc,exchange_pow,← mul_assoc,map_mul]

/-- The noncommutative right remainder at t=1 is the sum of the
left coefficients. The new leading coefficient is unchanged. -/
theorem remove_one (n : ℕ) (p : ℕ → T.E) :
    ∃ q : ℕ → T.E, q n = p (n+1) ∧
      T.evalPoly (n+1) p = T.evalPoly n q * ((T.t : T.R)-1) +
        T.i (∑ j ∈ Finset.range (n+2), p j) := by
  induction n with
  | zero =>
    refine ⟨fun _ => p 1,rfl,?_⟩
    rw [poly_succ,poly_zero,poly_zero,Finset.sum_range_succ,Finset.sum_range_one,
      map_add,mul_sub,mul_one,pow_one]
    abel
  | succ n ih =>
    obtain ⟨q,hq,he⟩ := ih
    let a := p (n+2)
    let r := fun j => (if j ≤ n then q j else 0) + a
    refine ⟨r,by simp [r,a],?_⟩
    have hr : T.evalPoly (n+1) r =
        T.evalPoly n q + T.i a * ∑ j ∈ Finset.range (n+2), (T.t : T.R)^j := by
      rw [evalPoly,Finset.mul_sum]
      have h : ∑ j ∈ Finset.range (n+2), T.i (if j ≤ n then q j else 0) * (T.t : T.R)^j =
          T.evalPoly n q := by
        rw [Finset.sum_range_succ,ite_eq_right (by omega),map_zero,zero_mul,add_zero]
        exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
      rw [← h,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [show r j = _ + a from rfl,map_add,add_mul]
    rw [T.poly_succ (n+1),he,hr,add_mul,mul_assoc (T.i a),geom_sum_mul,
      mul_sub (T.i a),mul_one,Finset.sum_range_succ p (n+2),map_add]
    change T.evalPoly n q * ((T.t : T.R)-1) + _ + T.i a * (T.t : T.R)^(n+2) =
      _ + (_ + T.i a)
    abel

theorem peel_polynomial (h : DifferenceClosed T.σ) (n) (p : ℕ → T.E)
    (h₀ : p 0 ≠ 0) (hn : p (n+1) ≠ 0) :
    ∃ (g : T.Eˣ) (q : ℕ → T.E), q n ≠ 0 ∧
      T.evalPoly (n+1) p * T.j g = T.evalPoly n q * ((T.t : T.R)-1) := by
  obtain ⟨g,hg⟩ := h (n+1) (Nat.succ_pos _) (fun j => p j.val) 0 (mul_ne_zero h₀ hn)
  let r (j : ℕ) := p j * (T.σ ^ j) g
  have hr : ∑ j ∈ Finset.range (n+2), r j = 0 := (Fin.sum_univ_eq_sum_range r _).symm.trans hg
  obtain ⟨q,hq,he⟩ := T.remove_one n r
  rw [hr,map_zero,add_zero] at he
  refine ⟨g,q,?_,(T.eval_coeff _ _ _).trans he⟩
  rw [hq]
  exact mul_ne_zero hn ((map_ne_zero_iff _ (T.σ ^ (n+1)).injective).mpr g.ne_zero)

/-- A finite-codimension left ideal contains a polynomial with nonzero
leading coefficient. This proof uses the opposite right vector space
to avoid changing the side of coefficients. -/
theorem polynomial_multiple {x : T.R} (hx : x ≠ 0) :
    ∃ (n : ℕ) (p : ℕ → T.E), p n ≠ 0 ∧ T.evalPoly n p ∈ Ideal.span {x} := by
  classical
  let _ := T.alt.dual.scalar
  let M := (T.alt.dual.times (op x)).range
  let u := fun n : ℕ => M.mkQ (op ((T.t : T.R)^n))
  have : Module.Finite T.Eᵐᵒᵖᵐᵒᵖ (T.Rᵐᵒᵖ ⧸ M) := (T.codims hx).2.1
  have h := Module.Finite.not_linearIndependent_of_infinite (R := T.Eᵐᵒᵖᵐᵒᵖ) u
  rw [linearIndependent_iff'] at h
  push Not at h
  obtain ⟨s,a,he,i,hi,hn⟩ := h
  let r := s.filter (fun j => a j ≠ 0)
  obtain ⟨n,hmem,hmax⟩ := r.exists_max_image id ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  let p (j) := if j ∈ r then (a j).unop.unop else 0
  refine ⟨n,p,?_,?_⟩
  · rw [show p n = (a n).unop.unop from ite_eq_left hmem]
    exact fun h => (Finset.mem_filter.mp hmem).2 (congrArg (fun z => op (op z)) h)
  have he' : ∑ j ∈ r, a j • u j = 0 :=
    (Finset.sum_filter_of_ne (s := s) (f := fun j => a j • u j) (p := fun j => a j ≠ 0)
      (fun j _ h h' => h (by rw [h',zero_smul]))).trans he
  have hp : op (T.evalPoly n p) ∈ M := by
    apply (Submodule.Quotient.mk_eq_zero M).mp
    let o : T.R →+ T.Rᵐᵒᵖ := opAddEquiv.toAddMonoidHom
    change M.mkQ (o (T.evalPoly n p)) = 0
    rw [evalPoly,map_sum,map_sum]
    rw [← Finset.sum_subset (s₁ := r) (s₂ := Finset.range (n+1))
      (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax _ hj))) (by
        intro j _ hj
        simp [p,hj])]
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) he'
    rw [show p j = (a j).unop.unop from ite_eq_left hj]
    exact M.mkQ.map_smul (a j) (op ((T.t : T.R)^j))
  obtain ⟨b,hb⟩ := hp
  exact Ideal.mem_span_singleton'.mpr ⟨b.unop,congrArg unop hb⟩

end Twins
end
end FreeCenter
