module

public import FreeCenter.Fields.Division

/-! Skew transcendence of t from the alternating-word length and the
nonzero unit 1+t in D, `aux:ring`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


theorem s_inv_outside : (↑T.s⁻¹ : T.R) ∉ T.alt.P.K := by
  intro h
  have hh : (↑(T.s ^ 2) : T.R) ∈ T.alt.P.K := by
    rw [T.square_s,j_val]
    exact T.alt.in_base T.c
  have he := mul_mem hh h
  rw [← Units.val_mul,pow_two,mul_inv_cancel_right] at he
  exact T.alt.outside false he

theorem height_power (n : ℕ) :
    (T.t : T.R)^n ∈ T.alt.layer (2*n) ∧ (T.t : T.R)^n ∉ T.alt.ending (2*n) true := by
  have h₀ : (T.s' : T.R) ∈ T.alt.P.side true := T.alt.mem _
  have h₁ : (↑T.s⁻¹ : T.R) ∈ T.alt.P.side false := by
    rw [s,← map_inv,j₀_val]
    exact T.i₀.mem_range_self _
  induction n with
  | zero =>
    rw [pow_zero,mul_zero,Alternating.ending_zero,AddSubgroup.mem_bot]
    exact ⟨T.alt.one_layer _,one_ne_zero⟩
  | succ n ih =>
    have ha := T.alt.le_layer _ _ (T.alt.append ih.1 h₀)
    have hb := T.alt.grow ih.1 ih.2 h₀ (T.alt.outside true)
    rw [pow_succ,t,Units.val_mul,← mul_assoc,Nat.mul_succ]
    exact ⟨T.alt.le_layer _ _ (T.alt.append ha h₁), T.alt.grow (i := false) ha hb h₁ T.s_inv_outside⟩

theorem highest_power {a : T.E} (ha : a ≠ 0) (n) :
    T.i a * (T.t : T.R)^n ∉ T.alt.ending (2*n) true := by
  have hr : T.alt.Regular (T.i a) 0 :=
    ⟨T.alt.base_layer _ _,fun i => by
      rw [Alternating.ending_zero,AddSubgroup.mem_bot]
      exact T.alt.base_ne ha⟩
  simpa only [zero_add] using T.alt.strict hr (T.height_power n).1 (T.height_power n).2

theorem t_not_coeff (a : T.E) : (T.t : T.R) ≠ T.i a := by
  intro he
  have hn := (T.height_power 1).2
  rw [pow_one,he] at hn
  exact hn (T.alt.lower (n := 0) (by decide) _ (T.alt.base_layer _ a))

theorem tD_not_coeff (a : T.E) : (T.tD : T.D) ≠ T.inE a :=
  fun h => T.t_not_coeff a (T.full.injective h)

theorem one_add_ne : (1 : T.D) + T.tD ≠ 0 := by
  intro h
  exact T.tD_not_coeff (-1) ((eq_neg_of_add_eq_zero_right h).trans (by rw [map_neg,map_one]))

def u : T.Dˣ := Units.mk0 _ T.one_add_ne
theorem u_val : (T.u : T.D) = 1 + T.tD := rfl

theorem independent_t : IndependentPowers T.inE.toRingHom (T.tD : T.D) := by
  classical
  intro s p he j hj
  by_contra hn
  let m := s.sup Int.natAbs
  have hm (l : ℤ) (hl : l ∈ s) : 0 ≤ l + m := by
    have := Finset.le_sup (f := Int.natAbs) hl
    unfold m
    omega
  let d (l : ℤ) := (l + m).toNat
  let term (l) := T.i (p l) * (T.t : T.R) ^ d l
  have hz : ∑ l ∈ s, term l = 0 := by
    apply T.full.injective
    rw [map_sum,map_zero]
    conv_rhs => rw [← zero_mul ((T.tD : T.D)^m),← he,Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hd : (d l : ℤ) = l + m := Int.toNat_of_nonneg (hm l hl)
    unfold term
    rw [map_mul, map_pow,← zpow_natCast (T.ofR (T.t : T.R)),
      hd,mul_assoc]
    change T.inE.toRingHom _ * (T.tD : T.D) ^ _ = _
    rw [zpow_add₀ T.tD.ne_zero, zpow_natCast]
  let r := s.filter (fun l => p l ≠ 0)
  have he' : ∑ l ∈ r, term l = 0 := Eq.trans (Finset.sum_filter_of_ne
    (fun l _ hl hp => hl (by simp [term,hp]))) hz
  obtain ⟨a,ha,hu⟩ := r.exists_max_image id ⟨j,Finset.mem_filter.mpr ⟨hj,hn⟩⟩
  rw [← Finset.add_sum_erase _ _ ha,add_eq_zero_iff_eq_neg] at he'
  apply T.highest_power (Finset.mem_filter.mp ha).2 (d a)
  change term a ∈ _
  rw [he']
  apply neg_mem
  apply AddSubgroup.sum_mem
  intro l hl
  obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hl
  have hlt : l < a := lt_of_le_of_ne (hu l hr) hne
  have h₁ := hm l (Finset.mem_filter.mp hr).1
  have h₂ : 0 + 2*d l < 2*d a := by unfold d; omega
  exact T.alt.lower h₂ _ (T.alt.mul_layer (T.alt.base_layer 0 (p l)) (T.height_power _).1)

end Twins
end
end FreeCenter
