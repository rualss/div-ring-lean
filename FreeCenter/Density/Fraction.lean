module

public import FreeCenter.Density.Lengths

/-! The left fraction in `thm:dense`, including 0 and −1.
The denominator uses two conjugates per term in the main case.
The numerator uses six. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {G : Type*} [Group G]


section
variable {D : Type*} [DivisionRing D]

theorem left_difference {z x y m a b : Dˣ} (hy : (y : D) = (x : D) + z)
    (ha : a*z = z*m) (hb : b*y = y*m) (hn : ¬ Commute (x⁻¹*z) m) :
    a ≠ b ∧ ((a : D) - b)⁻¹ * (↑(b*x) - (↑(x*m) : D)) = z := by
  have he : (↑(b*x) : D) - ↑(x*m) = ((a : D) - b) * z := by
    rw [sub_mul,sub_eq_sub_iff_add_eq_add,← Units.val_mul a z,ha]
    have hh := congrArg Units.val hb
    rw [Units.val_mul,Units.val_mul,hy,mul_add,add_mul] at hh
    rw [add_comm (↑(z*m) : D),Units.val_mul,Units.val_mul,Units.val_mul]
    exact hh
  have hd : a ≠ b := by
    rintro rfl
    rw [sub_self,zero_mul,sub_eq_zero] at he
    have hc : a*x = x*m := Units.ext he
    apply hn
    change x⁻¹*z*m = m*(x⁻¹*z)
    apply mul_left_cancel (a := x)
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,← mul_assoc x m,← hc,mul_assoc,
      mul_inv_cancel_left,ha]
  exact ⟨hd,by rw [he,inv_mul_cancel_left₀ (sub_ne_zero.mpr (mt Units.ext hd))]⟩

variable {N : Subgroup Dˣ}

def frac (a b c d : N) : D :=
  ((a.val : D) - b.val)⁻¹ * ((c.val : D) - d.val)

/-- At most six signed conjugates by elements of N in every slot. -/
def ShortFraction (g : N) (z : D) : Prop :=
  ∃ a b c d : N, a ≠ b ∧ ConjugateLength g 6 a ∧ ConjugateLength g 6 b ∧
    ConjugateLength g 6 c ∧ ConjugateLength g 6 d ∧ frac a b c d = z

theorem ShortFraction.zero {g : N} (hg : g ≠ 1) : ShortFraction g 0 :=
  ⟨g,1,1,1,hg,(ConjugateLength.self _).mono (by decide),.one ..,.one ..,.one ..,
    by rw [frac,sub_self,mul_zero]⟩

theorem ShortFraction.neg_one {g : N} (hg : g ≠ 1) : ShortFraction g (-1) := by
  have hh : (g.val : D) ≠ (1 : N).val := fun e => hg (Subtype.ext (Units.ext e))
  refine ⟨g,1,1,g,hg,(ConjugateLength.self _).mono (by decide),.one ..,.one ..,
    (ConjugateLength.self _).mono (by decide),?_⟩
  rw [frac,← neg_sub (g.val : D),mul_neg,inv_mul_cancel₀ (sub_ne_zero.mpr hh)]

theorem ShortFraction.finish [N.Normal] {g x y m : N} {z : Dˣ}
    (hx : ConjugateLength g 4 x) (hy : (y.val : D) = (x.val : D)+z)
    (hm : ConjugateLength g 2 m) (hm' : ConjugateLength g 2 (restrictConj N z m))
    (hn : ¬ Commute (x.val⁻¹*z) m.val) : ShortFraction g (z : D) := by
  let a := restrictConj N z m
  let b := MulAut.conj y m
  have ha : a.val*z = z*m.val := by rw [show a = _ from rfl,restrictConj_val,MulAut.conj_apply,
    inv_mul_cancel_right]
  have hb : b.val*y.val = y.val*m.val :=
    congrArg Subtype.val (show b*y = y*m by rw [show b = MulAut.conj y m from rfl,MulAut.conj_apply,
      inv_mul_cancel_right])
  obtain ⟨he,hf⟩ := left_difference hy ha hb hn
  exact ⟨a,b,b*x,x*m,fun h => he (congrArg Subtype.val h),hm'.mono (by decide),
    (hm.conj y).mono (by decide),(hm.conj y).mul hx,hx.mul hm,hf⟩

def Fractions (M : Subgroup N) (g : N) : Set D :=
  {z | ∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, a ≠ b ∧
    ConjugateLength g 6 a ∧ ConjugateLength g 6 b ∧ ConjugateLength g 6 c ∧
    ConjugateLength g 6 d ∧ frac a b c d = z}

theorem ShortFraction.mem {M : Subgroup N} [M.Normal] {g : N} {z : D} (h : ShortFraction g z)
    (hg : g ∈ M) : z ∈ Fractions M g := by
  obtain ⟨a,b,c,d,he,ha,hb,hc,hd,hf⟩ := h
  exact ⟨a,ha.mem hg,b,hb.mem hg,c,hc.mem hg,d,hd.mem hg,he,ha,hb,hc,hd,hf⟩

end
end
end FreeCenter
