module

public import FreeCenter.Reflection
public import FreeCenter.GradedEC

/-! Quadratic division subrings inside the graded ambient field.
This is used for K ⊕ Ks and to take exactly the generated even
field at each step of `con:segments`. -/

@[expose] public section

namespace FreeCenter

variable {D : Type*} [DivisionRing D]

/-- Stability conditions on the proposed even part of an interval. -/
structure StableEven (G : Grading D) (s : Dˣ) (K : Subfield D) : Prop where
  odd : G.Odd s
  even : K ≤ G.even
  square : (s : D) * s ∈ K
  stable : ∀ a ∈ K, ad s a ∈ K

namespace StableEven

variable {G : Grading D} {s : Dˣ} {K : Subfield D} (h : StableEven G s K)

def Span (K : Subfield D) (s : Dˣ) (z : D) : Prop :=
  ∃ a ∈ K, ∃ b ∈ K, a + b * (s : D) = z

variable {x y : D}

theorem Span.base (hx : x ∈ K) : Span K s x := ⟨_,hx,0,zero_mem _, by simp⟩
theorem Span.letter : Span K s s := ⟨0,zero_mem _,1,one_mem _, by simp⟩

theorem Span.add (hx : Span K s x) (hy : Span K s y) : Span K s (x+y) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  obtain ⟨c,hc,d,hd,rfl⟩ := hy
  exact ⟨_,add_mem ha hc,_,add_mem hb hd, by rw [add_mul,add_add_add_comm]⟩

theorem Span.neg (hx : Span K s x) : Span K s (-x) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  exact ⟨_,neg_mem ha,_,neg_mem hb, by rw [neg_mul, ← neg_add]⟩

include h in
theorem mul (hx : Span K s x) (hy : Span K s y) : Span K s (x*y) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  obtain ⟨c,hc,d,hd,rfl⟩ := hy
  have he (t : D) : ad s t * s = s * t := ((ad_eq_iff _ _ _).mp rfl).symm
  refine ⟨_,add_mem (mul_mem ha hc) (mul_mem (mul_mem hb (h.stable d hd)) h.square),
    _,add_mem (mul_mem ha hd) (mul_mem hb (h.stable c hc)),?_⟩
  simp only [add_mul, mul_add, mul_assoc]
  rw [← mul_assoc (ad s d), he, he, mul_assoc (s : D)]
  ac_rfl

include h in
theorem inv (hx : Span K s x) : Span K s x⁻¹ := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  by_cases hz : a = 0
  · rw [hz, zero_add, mul_inv_rev]
    have hs : Span K s (s : D)⁻¹ := by
      refine ⟨0,zero_mem _,_,inv_mem h.square,?_⟩
      rw [zero_add, mul_inv_rev, inv_mul_cancel_right₀ s.ne_zero]
    exact h.mul hs (.base (inv_mem hb))
  let r := a⁻¹ * b
  let t := r * (s : D)
  have hr : r ∈ K := mul_mem (inv_mem ha) hb
  have ht : Span K s t := h.mul (.base hr) .letter
  have hm : Span K s (1-t) := by rw [sub_eq_add_neg]; exact (Span.base (one_mem K)).add ht.neg
  have hs : 1-t ≠ 0 := by
    intro he
    have ho := (show G.Even r from h.even hr).mul_odd h.odd
    rw [← show t = r * (s : D) from rfl, ← sub_eq_zero.mp he] at ho
    exact (show G.Even 1 from G.one).not_odd one_ne_zero ho
  have hh : t*t ∈ K := by
    have he : t*t = r * ad s r * ((s : D)*s) := by
      rw [mul_assoc r (ad s r), ← mul_assoc (ad s r), ← (ad_eq_iff s r _).mp rfl]
      simp only [t,mul_assoc]
    rw [he]
    exact mul_mem (mul_mem hr (h.stable r hr)) h.square
  have he : a + b * (s : D) = a * (1+t) := by
    rw [mul_add,mul_one,show a*t = b*(s : D) from by
      unfold t r; rw [← mul_assoc, mul_inv_cancel_left₀ hz]]
  rw [he, mul_inv_rev]
  apply h.mul _ (.base (inv_mem ha))
  have he' : (1+t) * (1-t) = 1-t*t := by
    rw [add_mul,one_mul,mul_sub,mul_one,← add_sub_assoc,sub_add_cancel]
  have hi' := h.mul hm (Span.base (inv_mem (sub_mem (one_mem K) hh)))
  rwa [← he', mul_inv_rev, mul_inv_cancel_left₀ hs] at hi'

include h in
/-- Taking the division closure creates no further even elements. -/
theorem closure_iff (z : D) :
    z ∈ Subfield.closure (insert (s : D) (K : Set D)) ↔ Span K s z := by
  constructor
  · intro hz
    induction hz using Subfield.closure_induction with
    | mem a ha => rcases ha with rfl | ha; exact .letter; exact .base ha
    | one => exact .base (one_mem _)
    | neg x _ hx => exact hx.neg
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact h.mul hx hy
    | inv x _ hx => exact h.inv hx
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact add_mem (Subfield.subset_closure (Or.inr ha))
      (mul_mem (Subfield.subset_closure (Or.inr hb)) (Subfield.subset_closure (Set.mem_insert _ _)))

include h in
theorem intersection :
    Subfield.closure (insert (s : D) (K : Set D)) ⊓ G.even = K := by
  refine le_antisymm ?_ (le_inf (fun _ hx => Subfield.subset_closure (Or.inr hx)) h.even)
  rintro z ⟨hz,he⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := (h.closure_iff _).mp hz
  have hy := (G.parts_unique (h.even ha) ((show G.Even b from h.even hb).mul_odd h.odd)).1
  rw [show G.proj _ = 0 from he, sub_zero] at hy
  exact hy.symm ▸ ha

end StableEven
end FreeCenter
