module

public import FreeCenter.Density.Character

/-! Every order-zero series is a commutator with t, by solving
the difference equation one coefficient at a time. This is the
skew-field input in `lem:density`(c). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Filter Topology

namespace Series

theorem ord_pow_t (n : ℤ) : ord ((t T : T.Series)^n) = n := by
  rw [power,ord_single _ one_ne_zero]

theorem ad_coeff (x : T.Series) (n) :
    coeff T ((t T : T.Series) * x * (t T : T.Series)⁻¹) n = T.σ (coeff T x n) := by
  rw [← zpow_neg_one,power,t_single,coeff_mul_single,map_one,mul_one,coeff_single_mul,
    one_mul,zpow_one,show n - (-1) - 1 = n by omega]

theorem solve (h : DifferenceClosed T.σ) (a : T.E) (ha : a ≠ 0) (b : T.E) :
    ∃ c : T.Eˣ, T.σ (c : T.E) - a*c = b := by
  obtain ⟨c,hc⟩ := h 1 (by decide) ![-a,1] b (by simpa using ha)
  rw [Fin.sum_univ_two] at hc
  refine ⟨c,?_⟩
  simpa [sub_eq_neg_add,neg_mul] using hc

def equation (w : T.Series) : T.Series →+ T.Series :=
  (AddMonoidHom.mulRight (t T : T.Series)⁻¹).comp (AddMonoidHom.mulLeft (t T : T.Series)) -
    AddMonoidHom.mulLeft w

theorem equation_coeff (w x : T.Series) (n) :
    coeff T (equation T w x) n = T.σ (coeff T x n) - coeff T (w*x) n := by
  rw [← ad_coeff,← coeff_sub]
  rfl

theorem equation_preserves {w : T.Series} (h : AtLeast 0 w) (i : ℤ) (x) (hx : AtLeast i x) :
    AtLeast i (equation T w x) := by
  intro n hn
  rw [equation_coeff,hx _ hn,map_zero,h.mul hx _ (by omega),sub_self]

theorem equation_at (w : T.Series) (i : ℤ) (a : T.E) :
    coeff T (equation T w (single T i a)) i = T.σ a - coeff T w 0*a := by
  rw [equation_coeff,coeff_single,ite_eq_left rfl,coeff_mul_single,sub_self,zpow_zero,
    AlgEquiv.one_apply]

open scoped commutatorElement

theorem order_zero_commutator (h : DifferenceClosed T.σ) (w : T.Seriesˣ)
    (ho : ord (w : T.Series) = 0) :
    ∃ a : T.Seriesˣ, ⁅t T,a⁆ = w := by
  have he : AtLeast 0 (w : T.Series) := ho ▸ ord_bound _
  have hn : coeff T w 0 ≠ 0 := ho ▸ leading_ne w.ne_zero
  have hs (i : ℤ) (_ : i ≥ 1) (b : T.E) :
      ∃ a, coeff T (equation T w (single T i a)) i = b := by
    obtain ⟨a,ha⟩ := solve T h _ hn b
    exact ⟨a,by rw [equation_at,ha]⟩
  obtain ⟨c,hc⟩ := solve T h _ hn 0
  let x := single T 0 c
  have h₀ : AtLeast 1 (0 - equation T w x) := by
    rw [zero_sub]
    apply AtLeast.neg
    apply (equation_preserves T he _ x (single_bound T 0 _)).succ
    rw [show x = single T 0 c from rfl,equation_at,hc]
  obtain ⟨z,hz,heq⟩ := correct (equation T w) 1 (equation_preserves T he) hs x 0 h₀
  have hz' : z ≠ 0 := by
    apply (agree (x := x) (single_ne c.ne_zero 0) ?_).1
    rwa [show ord x = 0 from ord_single _ c.ne_zero,zero_add]
  refine ⟨Units.mk0 z hz',Units.ext ?_⟩
  change (t T : T.Series) * z * (t T : T.Series)⁻¹ - w * z = 0 at heq
  rw [commutatorElement_def]
  simp only [Units.val_mul,Units.val_inv_eq_inv_val,Units.val_mk0,sub_eq_zero.mp heq,
    mul_inv_cancel_right₀ hz']

end Series
end Twins
end
end FreeCenter
