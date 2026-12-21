module

public import FreeCenter.Stuth.Inner

/-! The two-term comparison for `base:stuth`. A simultaneous
normalizer before and after conjugation by 1+x either commutes
with x or inverts it when x acts by an outer automorphism. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Stuth

variable {D : Type*} [DivisionRing D] {K : Subfield D} {H : Subgroup Dˣ}
    {x y z g : Dˣ}


theorem normal_centralizer (h : H ≤ normalizer K) : H ≤ normalizer (centralizer K) := by
  apply norm_iff.mpr
  intro u hu a ha
  apply mem_centralizer.mpr
  intro b hb
  have he := congrArg (ad u) (mem_centralizer.mp ha _ (acts (h (inv_mem hu)) hb))
  simpa only [map_mul,← ad_mul,mul_inv_cancel,ad_one] using he

theorem inner_conj (hg : g ∈ normalizer K) (hx : x ∈ inner K) :
    MulAut.conj g x ∈ inner K := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  rw [map_mul]
  exact ⟨_,acts hg (show (a : D) ∈ K from ha),
    _,acts (normal_centralizer (H := normalizer K) le_rfl hg)
      (show (b : D) ∈ centralizer K from hb),rfl⟩

theorem compare_terms (hx : x ∈ normalizer K) (ho : x ∉ inner K)
    (hy : y ∈ normalizer K) (hz : z ∈ normalizer K) (hn : z ∉ inner K)
    (he : 1 + (z : D) = (y : D) + ↑(y*x)) :
    z = x ∨ z = x⁻¹ := by
  obtain ⟨s,hs,hs'⟩ := moved hn
  let a := ad z s
  let b := ad y s
  let c := ad (y*x) s
  have ha : a ∈ K := acts hz hs
  have hb : b ∈ K := acts hy hs
  have hc : c ∈ K := acts (mul_mem hy hx) hs
  have ht : s-a = (b-a)*(y : D) + (c-a)*↑(y*x) := by
    have hu : (z : D) * s = a*z := (ad_eq_iff ..).mp rfl
    have hv : (y : D) * s = b*y := (ad_eq_iff ..).mp rfl
    have hw : (↑(y*x) : D) * s = c*↑(y*x) := (ad_eq_iff ..).mp rfl
    rw [sub_mul,sub_mul,sub_add_sub_comm,← hv,← hw,← add_mul,← mul_add,← he,
      add_mul,one_mul,mul_add,mul_one,hu,add_sub_add_right_eq_sub]
  let d := (s-a)⁻¹*(b-a)
  let e := (s-a)⁻¹*(c-a)
  have hd : d ∈ K := mul_mem (inv_mem (sub_mem hs ha)) (sub_mem hb ha)
  have hf : e ∈ K := mul_mem (inv_mem (sub_mem hs ha)) (sub_mem hc ha)
  have he₁ : 1 = d*(y : D)+e*↑(y*x) := by
    unfold d e
    rw [mul_assoc,mul_assoc,← mul_add,← ht,inv_mul_cancel₀ (sub_ne_zero.mpr hs')]
  have he₂ : (z : D) = (1-d)*(y : D)+(1-e)*↑(y*x) := by
    rw [one_sub_mul,one_sub_mul,sub_add_sub_comm,← he₁,← he,add_sub_cancel_left]
  have h₁ := two_terms hx ho hy (one_mem (normalizer K)) hd hf he₁
  have h₂ := two_terms hx ho hy hz (sub_mem (one_mem _) hd) (sub_mem (one_mem _) hf) he₂
  rcases h₁ with h|h
  · have hh := sub_eq_zero.mp (h₂.resolve_left (by rw [h,sub_zero]; exact one_ne_zero))
    rw [h,← hh,zero_mul,zero_add,one_mul] at he₁
    have h' : y*x = 1 := Units.ext he₁.symm
    rw [h',Units.val_one,add_comm] at he
    exact .inr ((Units.ext (add_right_cancel he)).trans (eq_inv_of_mul_eq_one_left h'))
  · have hh := sub_eq_zero.mp (h₂.resolve_right (by rw [h,sub_zero]; exact one_ne_zero))
    rw [h,← hh,zero_mul,add_zero,one_mul] at he₁
    have h' : y = 1 := Units.ext he₁.symm
    rw [h',one_mul,Units.val_one] at he
    exact .inl (Units.ext (add_left_cancel he))

theorem dichotomy (hx : x ∈ normalizer K) (ho : x ∉ inner K)
    (hg : g ∈ normalizer K) {u : Dˣ} (hu : (u : D) = 1+x)
    (hu' : MulAut.conj u g ∈ normalizer K) :
    MulAut.conj g⁻¹ x = x ∨ MulAut.conj g⁻¹ x = x⁻¹ := by
  let y := g⁻¹ * MulAut.conj u g
  have hn : MulAut.conj g⁻¹ x ∉ inner K := by
    intro hh
    have := inner_conj hg hh
    rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply] at this
    exact ho this
  have hm : MulAut.conj g⁻¹ x ∈ normalizer K := by
    rw [MulAut.conj_apply]
    exact mul_mem (mul_mem (inv_mem hg) hx) (inv_mem (inv_mem hg))
  apply compare_terms hx ho (y := y) (mul_mem (inv_mem hg) hu') hm hn
  have he : MulAut.conj g⁻¹ u = y*u := by
    unfold y
    rw [MulAut.conj_apply,MulAut.conj_apply,inv_inv,mul_assoc,mul_assoc,inv_mul_cancel_right]
  have hh := congrArg Units.val he
  rw [← ad_unit,Units.val_mul,hu,map_add,map_one,ad_unit,mul_add,mul_one,← Units.val_mul] at hh
  exact hh

end Stuth
end
end FreeCenter
