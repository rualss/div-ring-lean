module

public import FreeCenter.Alternating.Fractions
public import Mathlib.GroupTheory.PushoutI

/-! No additional unit relations. The actual group pushout maps
isomorphically to the unit group in `prop:division`(a). -/

@[expose] public section

namespace FreeCenter

open Amalgam MulOpposite

universe u v w

noncomputable section


open Monoid

namespace UnitWord

variable {H : Type*} [Group H] {G : Bool → Type*} [∀ i, Group (G i)] (b : ∀ i, H →* G i)

/-- An alternating list of non-base factors following a single base
coefficient. The boolean records the last side. -/
inductive Reduced : Bool → ℕ → PushoutI b → Prop
  | start (i) (a : H) : Reduced i 0 (PushoutI.base b a)
  | step {i n x} (v : G i) (h : v ∉ (b i).range) (p : Reduced (!i) n x) :
      Reduced i (n+1) (x * PushoutI.of i v)

def Normal (x : PushoutI b) : Prop := ∃ i n, Reduced b i n x

variable {b} {i : Bool} {n : ℕ} {x : PushoutI b}

theorem Reduced.scalar (h : Reduced b i n x) (t : H) :
    Reduced b i n (x * PushoutI.base b t) := by
  cases h with
  | start i a => rw [← map_mul]; exact .start ..
  | @step i n x v hv hp =>
    rw [mul_assoc, ← PushoutI.of_apply_eq_base b i, ← map_mul]
    exact .step _ (fun he => hv (((b i).range.mul_mem_cancel_right
      (show b i t ∈ (b i).range from ⟨_,rfl⟩)).mp he)) hp

theorem Reduced.other (h : Reduced b (!i) n x) (a : G i) :
    Normal b (x * PushoutI.of i a) := by
  by_cases ha : a ∈ (b i).range
  · obtain ⟨t,rfl⟩ := ha
    rw [PushoutI.of_apply_eq_base]
    exact ⟨_,_,h.scalar t⟩
  exact ⟨_,_,h.step _ ha⟩

theorem Normal.append (h : Normal b x) (a : G i) : Normal b (x * PushoutI.of i a) := by
  obtain ⟨j,n,hj⟩ := h
  by_cases e : j = (!i)
  · subst j
    exact hj.other a
  obtain rfl : j = i := by cases i <;> cases j <;> simp_all
  cases hj with
  | start j t => exact (Reduced.start (b := b) (!j) t).other a
  | step v _ hp => rw [mul_assoc,← map_mul]; exact hp.other _

theorem normal (x : PushoutI b) : Normal b x := by
  suffices hh : ∀ y, Normal b y → Normal b (y*x) from by
    have h₀ : Normal b 1 := ⟨false,0,by rw [← map_one (PushoutI.base b)]; exact .start ..⟩
    simpa using hh 1 h₀
  induction x using PushoutI.induction_on with
  | of i a => exact fun _ h => h.append a
  | base t =>
    rintro y ⟨i,n,h⟩
    exact ⟨_,_,h.scalar _⟩
  | mul x y hx hy =>
    intro z hz
    rw [← mul_assoc]
    exact hy _ (hx _ hz)

end UnitWord

namespace Alternating

variable {E : Type u} {R : Type v} [DivisionRing E] [Ring R] [Nontrivial R]
  (T : Alternating E R)

def coeffUnit : Eˣ →* Rˣ := Units.map T.base.toMonoidHom

variable {G : Bool → Type*} [∀ i, Group (G i)] (b : ∀ i, Eˣ →* G i) (a : ∀ i, G i →* Rˣ)
  (h : ∀ i, (a i).comp (b i) = T.coeffUnit)
  (ha : ∀ i, Function.Injective (a i))
  (hr : ∀ i u, u ∈ (a i).range ↔ (u : R) ∈ T.P.side i)

include h ha in
theorem nonbase (i : Bool) {v : G i} (hv : v ∉ (b i).range) : (a i v : R) ∉ T.P.K := by
  intro hm
  obtain ⟨c,hc⟩ := T.as_base hm
  have hn : c ≠ 0 := fun he => (a i v).ne_zero (hc.symm.trans (he ▸ map_zero _))
  let t := Units.mk0 _ hn
  exact hv ⟨t,ha i ((DFunLike.congr_fun (h i) t).trans (Units.ext hc))⟩

include ha hr in
theorem height {x : PushoutI b} {n i} (p : UnitWord.Reduced b i n x) :
    (↑(PushoutI.lift a T.coeffUnit h x) : R) ∈ T.layer n ∧
    (↑(PushoutI.lift a T.coeffUnit h x) : R) ∉ T.ending n (!i) := by
  induction p with
  | start i t =>
    rw [PushoutI.lift_base,ending_zero]
    exact ⟨T.base_layer _ _,(T.coeffUnit t).ne_zero⟩
  | @step i n x v hv hp ih =>
    rw [map_mul,Units.val_mul,PushoutI.lift_of]
    rw [Bool.not_not] at ih
    have hm := (hr i (a i v)).mp ⟨_,rfl⟩
    exact ⟨T.le_layer _ i (T.append ih.1 hm),T.grow ih.1 ih.2 hm (T.nonbase b a h ha i hv)⟩

include ha hr in
theorem units_pushout : Function.Bijective (PushoutI.lift a T.coeffUnit h) := by
  let f := PushoutI.lift a T.coeffUnit h
  have he (x : PushoutI b) (hx : f x = 1) : x = 1 := by
    obtain ⟨i,n,hp⟩ := UnitWord.normal x
    cases hp with
    | start i t =>
      unfold f at hx
      rw [PushoutI.lift_base] at hx
      have ht : t = 1 := Units.ext (T.base.injective
        ((congrArg Units.val hx).trans (map_one _).symm))
      rw [ht,map_one]
    | @step i n x v hv hp =>
      have hh := (T.height b a h ha hr (hp.step v hv)).2
      unfold f at hx
      rw [hx,Units.val_one] at hh
      exact False.elim (hh (T.le_ending _ _ (T.one_layer _)))
  refine ⟨fun x y hxy => inv_mul_eq_one.mp (he (x⁻¹*y) (by
    rw [map_mul,map_inv]; exact inv_mul_eq_one.mpr hxy)), ?_⟩
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← T.factors_top]
  apply (Subgroup.closure_le _).mpr
  rintro u ⟨i,hi⟩
  obtain ⟨v,rfl⟩ := (hr i _).mpr hi
  exact ⟨_,PushoutI.lift_of _ _ _ _⟩

end Alternating
end
end FreeCenter
