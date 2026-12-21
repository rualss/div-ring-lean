module

public import FreeCenter.Central.Double
public import FreeCenter.UnitGeneration.Commutant
public import Mathlib.RingTheory.Artinian.Module

/-! Simplicity, non-Artinianity and the exact rank in `cor:center`.
Simplicity also follows from the kernel criterion of `prop:module`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


theorem simple_ring (h : DifferenceClosed T.σ) : IsSimpleRing T.R := by
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  let J : Ideal T.R :=
    { carrier := I
      add_mem' := fun ha hb => add_mem ha hb
      zero_mem' := zero_mem _
      smul_mem' := fun r _ hx => I.mul_mem_left r _ hx }
  obtain ⟨x,hx⟩ := T.alt.principal_left J
  have hm : x ∈ J := hx.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  by_cases hn : x = 0
  · left
    apply TwoSidedIdeal.ext
    intro a
    change a ∈ J ↔ a = 0
    rw [hx,hn,Ideal.span_singleton_eq_bot.mpr rfl]
    rfl
  right
  have hk : (T.operator x).ker ≤ (T.operator 1).ker := by
    intro a ha
    by_cases hz : a = 0
    · rw [hz]; exact zero_mem _
    obtain ⟨b,hb⟩ := (T.operator_properties h hn).1 1
    let r := T.i₀ (b*a⁻¹)
    have he : x*r ∈ J := I.mul_mem_right _ _ hm
    rw [hx,Ideal.mem_span_singleton'] at he
    obtain ⟨c,hc⟩ := he
    have hh := congrArg (fun z => z • a) hc
    change (c*x) • a = (x*r) • a at hh
    rw [mul_smul,mul_smul,show x • a = 0 from ha,smul_zero,
      show r • a = b from (T.smul_A _ _).trans (inv_mul_cancel_right₀ hz _),
      show x • b = 1 from hb] at hh
    exact False.elim (zero_ne_one hh)
  apply I.one_mem_iff.mp
  change 1 ∈ J
  rw [hx]
  exact ((T.ideal_iff_kernel h hn).mpr hk) (Ideal.subset_span (Set.mem_singleton _))

theorem not_artinian : ¬ IsArtinianRing T.R ∧ ¬ IsArtinianRing T.Rᵐᵒᵖ := by
  have hn := mem_nonZeroDivisors_of_ne_zero T.delta_ne
  exact ⟨fun _ => T.delta_nonunit (IsArtinianRing.isUnit_of_mem_nonZeroDivisors hn),
    fun _ => T.delta_nonunit (IsArtinianRing.isUnit_of_mem_nonZeroDivisors_of_mulOpposite hn)⟩

theorem countable_D [Countable T.A] [Countable T.B] : Countable T.D :=
  countable_generated ((Set.countable_range T.inA).union (Set.countable_range T.inB))
    (Amalgam.generate_fractions T.f.toRingHom T.g.toRingHom)

theorem rank [Countable T.A] [Countable T.B] : Module.rank k T.D = Cardinal.aleph0 := by
  apply le_antisymm ((rank_le_card _ _).trans (Cardinal.mk_le_aleph0_iff.mpr T.countable_D))
  apply le_of_not_gt
  intro h
  have := Module.rank_lt_aleph0_iff.mp h
  have := Algebra.IsAlgebraic.of_finite k T.D
  exact (IndependentPowers.transcendental (i := T.inE) T.independent_t)
    (Algebra.IsAlgebraic.isAlgebraic _)

theorem monomial_action (i : ℤ) (b : Bool) (x : T.E) :
    ad (T.tD^i * if b then T.sD else 1) (T.inE x) =
      T.inE ((T.σ^i) (if b then T.τ x else x)) := by
  cases b
  · exact (by simp only [Bool.false_eq_true,↓reduceIte,mul_one,T.ad_pow])
  · simp only [↓reduceIte,ad_mul,ad_s,ad_pow]

end Twins

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I)

theorem monomial_point (i : ℤ) (b : Bool) (m : ℤ) (x : S.P.E) :
    ad (L.twins.tD^i * if b then L.twins.sD else 1) (L.twins.inE (L.pt m x)) =
      L.twins.inE (L.pt (i + if b then -m else m) (if b then S.P.θ x else x)) := by
  rw [L.twins.monomial_action]
  change L.twins.inE ((L.σ^i) (if b then L.τ (L.pt m x) else L.pt m x)) = _
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,tau_pt,shift_pt]

/-- Every clause of `cor:center`, on the same pair of rings. -/
theorem center_and_rank [Nonempty ι] :
    centralizer (Set.range L.twins.inE) = (algebraMap k L.twins.D).fieldRange ∧
    ringCenter L.twins.D = (algebraMap k L.twins.D).fieldRange ∧
    IsSimpleRing L.twins.R ∧ ¬ IsArtinianRing L.twins.R ∧ ¬ IsArtinianRing L.twins.Rᵐᵒᵖ ∧
    Module.rank k L.twins.D = Cardinal.aleph0 :=
  ⟨L.centralizer_E,L.center,L.twins.simple_ring L.difference_closed,L.twins.not_artinian.1,
    L.twins.not_artinian.2,L.twins.rank⟩

end Limits
end
end FreeCenter
