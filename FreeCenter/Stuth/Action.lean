module

public import FreeCenter.Stuth.Trace

/-! A subnormal subgroup can act only by inner automorphisms
on a normalized division subring. The square calculation for x
and 2x leaves a small-characteristic case, excluded by a pair of
anticommuting square roots of −1. See `base:stuth`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Stuth

variable {D : Type*} [DivisionRing D] {K : Subfield D} {H : Subgroup Dˣ}
    {x y z g : Dˣ}


variable {n : ℕ}

theorem square_self (hs : GeneratesAt D n) (hl : Level n H) (h : H ≤ normalizer K)
    (hx : x ∈ H) (ho : x ∉ inner K) : (x : D)^2 = -1 :=
  square_of_outer hs hl h (h hx) ho hx (fun e => ho (center e)) (.refl x)

theorem characteristic (hs : GeneratesAt D n) (hl : Level n H) (h : H ≤ normalizer K)
    (hx : x ∈ H) (ho : x ∉ inner K) : -(1 : D) + -1 = 1 := by
  have he := square_self hs hl h hx ho
  have hn : (1 : D)+1 ≠ 0 := by
    intro hz
    rw [← add_eq_zero_iff_eq_neg.mp hz] at he
    apply ho
    apply own
    rw [mem_unitsOf]
    rcases sq_eq_one_iff.mp he with ha | ha
    · rw [ha]; exact one_mem _
    rw [ha]; exact neg_mem (one_mem _)
  let c := Units.mk0 _ hn
  have hc : c ∈ unitsOf K := K.add_mem K.one_mem K.one_mem
  have ho' : c*x ∉ inner K := fun hh => ho (((inner K).mul_mem_cancel_left (own hc)).mp hh)
  have hh : Commute (c*x) x := by
    apply Units.ext
    simp only [c,Units.val_mul,Units.val_mk0,add_mul,one_mul,mul_add]
  have hu := square_of_outer hs hl h (mul_mem (own_norm hc) (h hx)) ho' hx
    (fun e => ho (center e)) hh
  rw [Units.val_mul,Units.val_mk0,add_mul,one_mul,sq,add_mul,mul_add,← sq,he] at hu
  have hv : (-1 : D) + -1 = 1 := by
    apply add_left_cancel (a := (-1 : D) + -1)
    rw [hu,add_assoc,neg_add_cancel,add_zero]
  exact hv

theorem inverted (hs : GeneratesAt D n) (hl : Level n H) (h : H ≤ normalizer K)
    (hx : x ∈ H) (ho : x ∉ inner K) :
    ∃ y ∈ H, y ∉ inner K ∧ ¬Commute y x ∧ MulAut.conj y⁻¹ x = x⁻¹ := by
  let u := Units.mk0 _ (one_plus_ne ho)
  have hu : x ∈ joinAt H u := mem_join hx (one_plus_commutes rfl (.refl x))
  have he := hs _ (hl.join u) (fun ht => ho (center (ht hu)))
  obtain ⟨g,hg,hg'⟩ := generates_noncomm he ho
  have hw : ∃ w ∈ joinAt H u, w ∉ inner K ∧ ¬Commute w x := by
    by_cases hn : g ∈ inner K
    · exact ⟨g*x,mul_mem hg hu,fun ht => ho (((inner K).mul_mem_cancel_left hn).mp ht),
        fun hc => hg' (mul_right_cancel (hc.eq.trans (mul_assoc _ _ _).symm))⟩
    exact ⟨g,hg,hn,hg'⟩
  obtain ⟨w,hw,hn,hc⟩ := hw
  refine ⟨w,hw.1,hn,hc,(dichotomy (h hx) ho (h hw.1) (u := u) rfl (h hw.2)).resolve_left ?_⟩
  intro hh
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hh
  exact hc (by simpa using (show Commute w⁻¹ x from hh).inv_left)

theorem impossible_pair (hd : -(1:D) + -1 = 1) (hx : (x : D)^2 = -1)
    (hy : (y : D)^2 = -1) (he : MulAut.conj y⁻¹ x = x⁻¹) : Commute y x := by
  have hi : (↑x⁻¹ : D) = -(x : D) := by
    apply (Units.mul_right_inj x).mp
    rw [Units.mul_inv,mul_neg,← sq,hx,neg_neg]
  have ha : (x : D)*y = -((y : D)*x) := by
    rw [MulAut.conj_apply,inv_inv,mul_assoc,inv_mul_eq_iff_eq_mul] at he
    exact (congrArg Units.val he).trans (by rw [Units.val_mul,hi,mul_neg])
  have hs : ((x : D)+y)^2 = 1 := by
    refine Eq.trans ?_ hd
    rw [sq,add_mul,mul_add,mul_add,ha,← sq,← sq,hx,hy]
    abel
  have hh : Commute ((x : D)+y) (x : D) := by
    rcases sq_eq_one_iff.mp hs with h|h
    · rw [h]; exact Commute.one_left _
    rw [h]; exact (Commute.one_left _).neg_left
  apply Units.ext
  exact add_left_cancel (a := (x : D)*x) (by rw [Units.val_mul,Units.val_mul,← add_mul,hh.eq,mul_add])

theorem inner_action (hs : GeneratesAt D n) (hl : Level n H) (h : H ≤ normalizer K) :
    H ≤ inner K := by
  intro x hx
  by_contra ho
  obtain ⟨y,hy,hy',hc,he⟩ := inverted hs hl h hx ho
  exact hc (impossible_pair (characteristic hs hl h hx ho) (square_self hs hl h hx ho)
    (square_self hs hl h hy hy') he)

end Stuth
end
end FreeCenter
