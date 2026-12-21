module

public import FreeCenter.Hughes.Magnus

/-! A nonzero Magnus coefficient at the word of successive
syllables, in any rank. This is the faithfulness step for
the ordered free group in `rem:L537`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


namespace Magnus

variable {α : Type*} [DecidableEq α]

local notation "Func" => List α → ℤ

def clean (w : List α) := w.IsChain (· ≠ ·)

def front (a : α) (e : Bool) : FreeGroup α := FreeGroup.mk [(a,e)]

omit [DecidableEq α] in
theorem front_inv (a : α) : front a false = (FreeGroup.of a)⁻¹ := by
  rw [FreeGroup.of, FreeGroup.inv_mk]; rfl

theorem unchanged (g : FreeGroup α) (a : α) (e : Bool) (t : List α) (h : t.head? ≠ some a) :
    coeff (front a e * g) t = coeff g t := by
  cases e
  · have hh : plus a (coeff (front a false * g)) = coeff g := by
      rw [← coeff_left, front_inv, mul_inv_cancel_left]
    rw [← congrFun hh t]
    cases t with
    | nil => rfl
    | cons b w =>
      have hn : a ≠ b := fun he => h (by rw [he]; rfl)
      rw [plus,ite_eq_right hn,add_zero]
  · change coeff (FreeGroup.of a * g) t = _
    rw [coeff_left]
    cases t with
    | nil => rfl
    | cons b w =>
      have hn : a ≠ b := fun he => h (by rw [he]; rfl)
      rw [plus,ite_eq_right hn,add_zero]

theorem prepend (g : FreeGroup α) (a : α) (e : Bool) (t : List α) (h : t.head? ≠ some a) :
    coeff (front a e * g) (a::t) =
      if e then coeff g (a::t) + coeff g t else coeff g (a::t) - coeff g t := by
  cases e
  · have hh : plus a (coeff (front a false * g)) = coeff g := by
      rw [← coeff_left,front_inv,mul_inv_cancel_left]
    have he := congrFun hh (a::t)
    rw [plus,ite_eq_left rfl,unchanged g a false t h] at he
    exact eq_sub_of_add_eq he
  · change coeff (FreeGroup.of a * g) (a::t) = _
    rw [coeff_left,plus,ite_eq_left rfl]
    rfl

omit [DecidableEq α] in
theorem clean_cons {a : α} {t : List α} :
    clean (a::t) ↔ t.head? ≠ some a ∧ clean t := by
  cases t with
  | nil => simp [clean]
  | cons b w => simp [clean, ne_comm]

/-- On words with different adjacent letters, every nonzero
coefficient above length l starts with a and has length l + 1. -/
def bound (f : Func) (a : α) (l : ℕ) :=
  ∀ t : List α, clean t → f t ≠ 0 → t.length ≤ l ∨ (t.length = l+1 ∧ t.head? = some a)

theorem bound_next {g : FreeGroup α} {a : α} (e : Bool) {l : ℕ} (h : bound (coeff g) a l) :
    bound (coeff (front a e * g)) a l := by
  intro t ht hn
  by_cases ha : t.head? = some a
  · cases t with
    | nil => simp at ha
    | cons b w =>
      have hab : b = a := Option.some.inj ha
      subst b
      obtain ⟨hw,hw'⟩ := clean_cons.mp ht
      rw [prepend g a e w hw] at hn
      by_cases hz : coeff g (a::w) = 0
      · have hb : coeff g w ≠ 0 := by intro he; simp [he,hz] at hn
        have hle := (h w hw' hb).resolve_right (fun k => hw k.2)
        rw [List.length_cons]
        exact or_iff_not_imp_left.mpr fun _ => ⟨by omega,ha⟩
      exact h _ ht hz
  rw [unchanged g a e t ha] at hn
  exact h _ ht hn

def sign (e : Bool) (x y : ℤ) := if e then 0 < x*y else x*y < 0

theorem sign_nonzero {e : Bool} {x y : ℤ} (hs : sign e x y) : x ≠ 0 ∧ y ≠ 0 := by
  constructor <;> intro he <;> simp [sign,he] at hs

theorem improve (e : Bool) (x y : ℤ) (hy : y ≠ 0) (hx : x = 0 ∨ sign e x y) :
    sign e (if e then x + y else x - y) y := by
  have hp := mul_self_pos.mpr hy
  cases e <;> rcases hx with rfl | hs <;> simp only [sign, Bool.false_eq_true, ite_false,
    ite_true, zero_mul, add_mul, sub_mul] at * <;> omega

/-- A syllable and the coefficient left when deleting that syllable. -/
def witness (a : α) (e : Bool) (g : FreeGroup α) :=
  ∃ t : List α, clean (a::t) ∧ sign e (coeff g (a::t)) (coeff g t) ∧ bound (coeff g) a t.length

theorem first {a : α} (e : Bool) {g : FreeGroup α} {t : List α}
    (ht : clean (a::t)) (hn : coeff g t ≠ 0)
    (hu : ∀ w, clean w → coeff g w ≠ 0 → w.length ≤ t.length) :
    witness a e (front a e * g) := by
  have he : coeff g (a::t) = 0 := by
    by_contra hw
    exact Nat.not_succ_le_self _ (hu _ ht hw)
  have hc := (clean_cons.mp ht).1
  refine ⟨t,ht,?_,bound_next e fun w hw hn => .inl (hu w hw hn)⟩
  rw [prepend _ _ _ _ hc,unchanged _ _ _ _ hc]
  exact improve _ _ _ hn (.inl he)


theorem reduced_witness (l : List (α × Bool)) (a : α) (e : Bool)
    (h : FreeGroup.IsReduced ((a,e)::l)) :
    witness a e (FreeGroup.mk ((a,e)::l)) := by
  induction l generalizing a e with
  | nil =>
    rw [show FreeGroup.mk [(a,e)] = front a e * 1 from (mul_one _).symm]
    apply first (t := []) e (by simp [clean]) (by rw [coeff_one]; exact one_ne_zero)
    intro w _ hw
    rw [coeff_one] at hw
    cases w with
    | nil => exact le_rfl
    | cons => exact (hw rfl).elim
  | cons p l ih =>
    obtain ⟨b,f⟩ := p
    have hr := FreeGroup.isReduced_cons_cons.mp h
    obtain ⟨t,ht,hs,hb⟩ := ih b f hr.2
    let g := FreeGroup.mk ((b,f)::l)
    change witness _ _ (FreeGroup.mk ([(a,e)] ++ ((b,f)::l)))
    rw [← FreeGroup.mul_mk]
    by_cases ha : a = b
    · have he : e = f := hr.1 ha
      subst a e
      have hh := (clean_cons.mp ht).1
      refine ⟨t,ht,?_,bound_next f hb⟩
      change sign f (coeff (front b f * g) (b :: t)) (coeff (front b f * g) t)
      rw [prepend _ _ _ _ hh, unchanged _ _ _ _ hh]
      exact improve _ _ _ (sign_nonzero hs).2 (.inr hs)
    · apply first e (t := b::t) (clean_cons.mpr ⟨fun h => ha (Option.some.inj h).symm,ht⟩)
        (sign_nonzero hs).1
      intro w hw hn
      have hl := hb w hw hn
      rw [List.length_cons]
      omega

theorem faithful (g : FreeGroup α) (he : coeff g = delta) : g = 1 := by
  have hh := FreeGroup.isReduced_toWord (x := g)
  have he' : coeff (FreeGroup.mk g.toWord) = delta := by rwa [FreeGroup.mk_toWord]
  apply FreeGroup.toWord_eq_nil_iff.mp
  cases hm : g.toWord with
  | nil => rfl
  | cons p l =>
    obtain ⟨a,e⟩ := p
    rw [hm] at hh he'
    obtain ⟨t,_,hs,_⟩ := reduced_witness l a e hh
    exact ((sign_nonzero hs).1 (congrFun he' (a::t))).elim

theorem injective : Function.Injective (coeff (α := α)) := by
  intro g h he
  apply inv_mul_eq_one.mp
  apply faithful
  rw [coeff,map_mul,map_inv,Equiv.Perm.mul_apply,show act h delta = act g delta from he.symm]
  simp

end Magnus
end Hughes
end
end FreeCenter
