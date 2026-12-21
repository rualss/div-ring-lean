module

public import FreeCenter.Recovery.Reciprocal

/-! Transcendence of the lifted image over the target center, and
a coefficient test for the last normalization in `prop:additive`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


variable {L : Type w} [DivisionRing L]

open MulOpposite

variable {φ : Vˣ →* Lˣ} {m : Mobius k}

theorem ScalarTest.nontrivial (h : ScalarTest k φ) {x : Vˣ} (hx : TransUnit k x) :
    φ x ≠ 1 := fun he => transcendental_not_scalar (show Transcendental k (x : V) from hx)
      ((h x).mp (he.symm ▸ one_mem _))

theorem ScalarTest.distinct_powers (h : ScalarTest k φ) {x : Vˣ} (hx : TransUnit k x) :
    Function.Injective fun n : ℕ => (φ x : L)^n := by
  have hn {a b : ℕ} (e : (φ x : L)^a = (φ x : L)^b) (ha : a < b) : False := by
    have hh : (φ x)^a = (φ x)^b := Units.ext (by rw [Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val,e])
    have he := h.nontrivial (hx.pow (Nat.sub_pos_of_lt ha))
    apply he
    rw [map_pow]
    apply mul_left_cancel (a := φ x ^ a)
    rw [← pow_add,Nat.add_sub_of_le ha.le,mul_one,hh]
  intro a b he
  exact le_antisymm (le_of_not_gt (hn he.symm)) (le_of_not_gt (hn he))

open Polynomial

theorem ScalarTest.image_trans (hs : ScalarTest k φ) (h : EC k V)
    {x : Vˣ} (hx : TransUnit k x) : Transcendental (Subring.center L) (φ x : L) := by
  classical
  let Y : L := φ x
  let K := generated (Subring.center L) ({Y} : Set L)
  let _ := generatedField (Subring.center L) (V := L) (X := {Y}) (Set.pairwise_singleton _ _)
  let z : K := ⟨Y,subset_generated _ _ rfl⟩
  let i := generatedMap (Subring.center L) ({Y} : Set L)
  have he (n : ℕ) : i (z^(n+1)) = Y^(n+1) := map_pow i _ _
  have hi : Function.Injective fun n : ℕ => z^(n+1) := by
    intro n m hnm
    exact Nat.succ.inj (hs.distinct_powers hx ((he n).symm.trans
      ((congrArg i hnm).trans (he m))))
  rintro ⟨p,hp,hz⟩
  have hm : Set.range (fun n : ℕ => z^(n+1)) ⊆ (p.aroots K).toFinset := by
    rintro _ ⟨n,rfl⟩
    rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_aroots]
    refine ⟨hp,i.toRingHom.injective ?_⟩
    obtain ⟨g,hg⟩ := h.unit_conjugate hx (hx.pow (n := n+1) (by omega))
    have hc : innerAlg (Subring.center L) (φ g) Y = Y^(n+1) := by
      have ht : MulAut.conj (φ g) (φ x) = (φ x)^(n+1) := by
        rw [← map_pow,← hg,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]
      exact (congrArg Units.val ht).trans (Units.val_pow_eq_pow_val _ _)
    change i (aeval _ p) = i 0
    rw [← aeval_algHom_apply,he,← hc,aeval_algHom_apply,hz,map_zero,map_zero]
  exact (Set.infinite_range_of_injective hi) ((Finset.finite_toSet _).subset hm)

theorem quadratic_zero {y : L} (ht : Transcendental (Subring.center L) y)
    {a b c : L} (ha : a ∈ Subring.center L) (hb : b ∈ Subring.center L) (hc : c ∈ Subring.center L)
    (h : a + b*y + c*y^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let p : Polynomial (Subring.center L) := C ⟨a,ha⟩ + C ⟨b,hb⟩ * X + C ⟨c,hc⟩ * X^2
  have he : p = 0 := by
    apply transcendental_iff_injective.mp ht
    rw [show p = C _ + C _ * X + C _ * X^2 from rfl, map_add,map_add,map_mul,map_mul,
      aeval_C,aeval_C,aeval_C,aeval_X,aeval_X_pow,map_zero]
    exact h
  have ha' := congrArg (fun q : Polynomial (Subring.center L) => q.coeff 0) he
  have hb' := congrArg (fun q : Polynomial (Subring.center L) => q.coeff 1) he
  have hc' := congrArg (fun q : Polynomial (Subring.center L) => q.coeff 2) he
  simp [p] at ha' hb' hc'
  exact ⟨ha',hb',hc'⟩

end
end FreeCenter
