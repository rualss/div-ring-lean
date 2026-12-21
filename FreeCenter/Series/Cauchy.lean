module

public import FreeCenter.Density.Approximation
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! Completeness of the t-adic series field and density of Q, in
the completion used for `aux:series`, `aux:embedding` and `lem:density`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


namespace Series

open Filter Topology

/-- Choose arbitrarily accurate representatives and pass to their
successive coefficients. This works for every nontrivial filter. -/
theorem cauchy_limit (f : Filter T.Series) [f.NeBot]
    (h : ∀ m : ℤ, ∀ᶠ p in f ×ˢ f, AtLeast m (p.1 - p.2)) :
    ∃ z, f ≤ 𝓝 z := by
  choose x hx using fun n : ℕ => (h (0+n)).curry.exists
  have he (n : ℕ) : AtLeast (0+n : ℤ) (x (n+1)-x n) := by
    obtain ⟨y,ha,hb⟩ := ((hx (n+1)).and (hx n)).exists
    have hu := (ha.mono (show (0+n:ℤ) ≤ 0+↑(n+1) by omega)).sub hb
    rwa [sub_sub_sub_cancel_right] at hu
  obtain ⟨z,hz⟩ := complete 0 x he
  refine ⟨z,?_⟩
  apply (tendsto_id'.mp ∘ converges.mpr)
  intro m
  filter_upwards [hx m.toNat] with y hy
  have hu := ((hz m.toNat).add hy).neg
  rw [sub_add_sub_cancel,neg_sub] at hu
  exact hu.mono (by omega)

/-- The uniformity is the one induced by the t-adic additive
neighborhoods. Its topology is the same one as in the GL₂ theorem. -/
theorem completion :
    let _ := IsTopologicalAddGroup.rightUniformSpace T.Series
    CompleteSpace T.Series ∧ DenseRange (embed T) := by
  let _ := IsTopologicalAddGroup.rightUniformSpace T.Series
  have : IsUniformAddGroup T.Series := isUniformAddGroup_of_addCommGroup
  refine ⟨⟨fun {f} hf => ?_⟩,dense T⟩
  obtain ⟨hne,ht⟩ := (IsUniformAddGroup.cauchy_iff_tendsto f).mp hf
  apply cauchy_limit T f
  intro m
  simpa only [sub_zero] using converges.mp ht m


/-- Both limits in the same integer parameter, for any two rational
Laurent functions. The prescribed denominators are nonzero for n > 0. -/
theorem approximate_pair (a b : T.Q) :
    (∀ n : ℤ, 0 < n → (1 : T.Q) + T.tQ ^ n ≠ 0) ∧
    Tendsto (fun n => pair T (approx T a (T.τQ.symm b) n)) atTop
      (𝓝 (embed T a, embed T b)) := by
  constructor
  · intro n hn he
    have hh := congrArg (embed T) he
    rw [map_add,map_one,map_zpow₀,embed_t,power,map_zero] at hh
    have hc := congrArg (fun x => coeff T x 0) hh
    change coeff T (1 + single T n 1) 0 = coeff T 0 0 at hc
    rw [coeff_add,coeff_one,coeff_single,ite_eq_left rfl,ite_eq_right hn.ne,add_zero,coeff_zero] at hc
    exact one_ne_zero hc
  · have hh := (approx_limit T a (T.τQ.symm b)).prodMk_nhds
      (approx_limit T b (T.τQ a))
    simpa only [pair,reflected,RingEquiv.apply_symm_apply] using hh

end Series
end Twins
end
end FreeCenter
