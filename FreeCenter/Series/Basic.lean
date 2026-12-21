module

public import FreeCenter.Fields.Components
public import Mathlib.RingTheory.HahnSeries.Multiplication

/-! Skew Laurent series for `aux:series` and `aux:embedding`.
Store aᵢ as aᵢtⁱ in the coefficient ring D of an ordinary Hahn
series. Multiplication then implements exactly the twist σⁱ. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


def mono (n : ℤ) (a : T.E) : T.D := T.inE a * (T.tD : T.D)^n

theorem mono_inj (n : ℤ) : Function.Injective (T.mono n) :=
  fun _ _ he => T.inE.toRingHom.injective (mul_right_cancel₀ (zpow_ne_zero n T.tD.ne_zero) he)

@[simp] theorem mono_zero (n) : T.mono n 0 = 0 := by rw [mono,map_zero,zero_mul]
@[simp] theorem mono_const (a) : T.mono 0 a = T.inE a := by rw [mono,zpow_zero,mul_one]
theorem mono_add (n a b) : T.mono n (a+b) = T.mono n a + T.mono n b := by
  rw [mono,map_add,add_mul]; rfl

theorem mono_mul (n m : ℤ) (a b) :
    T.mono n a * T.mono m b = T.mono (n+m) (a*(T.σ^n) b) := by
  have he := (ad_eq_iff ..).mp (T.ad_pow n b)
  rw [Units.val_zpow_eq_zpow_val] at he
  rw [mono,mono,mono,map_mul,zpow_add₀ T.tD.ne_zero,mul_assoc,← mul_assoc _ (T.inE b),
    he,mul_assoc,mul_assoc]

def slice (n : ℤ) : AddSubgroup T.D where
  carrier := Set.range (T.mono n)
  zero_mem' := ⟨_,T.mono_zero n⟩
  add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_,T.mono_add n a b⟩
  neg_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨-a,by rw [mono,map_neg,neg_mul]; rfl⟩

def seriesRing : Subring (HahnSeries ℤ T.D) where
  carrier := {x | ∀ n, x.coeff n ∈ T.slice n}
  zero_mem' := fun _ => zero_mem _
  one_mem' := by
    intro n
    rw [HahnSeries.coeff_one]
    split
    · subst n; exact ⟨1,by rw [mono_const,map_one]⟩
    · exact zero_mem _
  add_mem' := fun hx hy n => add_mem (hx n) (hy n)
  neg_mem' := fun hx n => neg_mem (hx n)
  mul_mem' := by
    intro x y hx hy n
    rw [HahnSeries.coeff_mul]
    apply AddSubgroup.sum_mem
    rintro ⟨a,b⟩ h
    obtain ⟨_,_,he⟩ := Finset.mem_antidiagonal.mp h
    change a+b = n at he
    obtain ⟨r,hr⟩ := hx a
    obtain ⟨s,hs⟩ := hy b
    subst n
    exact ⟨_,(T.mono_mul a b r s).symm.trans (congrArg₂ (· * ·) hr hs)⟩

/-- All skew Laurent series with support bounded below. -/
def Series := ↥T.seriesRing

instance seriesRingInst : Ring T.Series := inferInstanceAs (Ring T.seriesRing)
instance seriesNontrivial : Nontrivial T.Series := inferInstanceAs (Nontrivial T.seriesRing)
instance seriesNoZeroDivisors : NoZeroDivisors T.Series :=
  inferInstanceAs (NoZeroDivisors T.seriesRing)

namespace Series

def val : T.Series →+* HahnSeries ℤ T.D := T.seriesRing.subtype

theorem val_injective : Function.Injective (val T) := Subtype.val_injective

theorem exists_coeff (x : T.Series) (n) : ∃ a, T.mono n a = (val T x).coeff n :=
  (show ∀ l, (val T x).coeff l ∈ T.slice l from (show T.seriesRing from x).prop) n

def coeff (x : T.Series) (n : ℤ) : T.E := (exists_coeff T x n).choose

theorem val_coeff (x n) : (val T x).coeff n = T.mono n (coeff T x n) :=
  (exists_coeff T x n).choose_spec.symm

def single (n : ℤ) (a : T.E) : T.Series :=
  (⟨HahnSeries.single n (T.mono n a),by
    intro m
    by_cases h : m = n
    · subst m; exact ⟨a,(HahnSeries.coeff_single_same ..).symm⟩
    · rw [HahnSeries.coeff_single_of_ne h]; exact zero_mem _⟩ : T.seriesRing)

theorem val_single (n a) : val T (single T n a) = HahnSeries.single n (T.mono n a) := rfl
theorem coeff_single (n a m) : coeff T (single T n a) m = if m = n then a else 0 := by
  apply T.mono_inj m
  rw [← val_coeff,val_single,HahnSeries.coeff_single]
  split
  · subst m; rfl
  · exact (T.mono_zero m).symm

theorem ext {x y : T.Series} (h : ∀ n, coeff T x n = coeff T y n) : x = y := by
  apply val_injective
  apply HahnSeries.ext
  funext n
  rw [val_coeff,val_coeff,h]

@[simp] theorem coeff_zero (n) : coeff T 0 n = 0 := by
  apply T.mono_inj n
  rw [← val_coeff,map_zero,HahnSeries.coeff_zero,T.mono_zero]

theorem coeff_add (x y n) : coeff T (x+y) n = coeff T x n + coeff T y n := by
  apply T.mono_inj n
  rw [← val_coeff,map_add,HahnSeries.coeff_add,val_coeff,val_coeff,T.mono_add]

def entry (n : ℤ) : T.Series →+ T.E := AddMonoidHom.mk' (fun x => coeff T x n)
  (fun _ _ => coeff_add ..)

theorem single_mul (n m a b) :
    single T n a * single T m b = single T (n+m) (a*(T.σ^n) b) := by
  apply val_injective
  rw [map_mul,val_single,val_single,HahnSeries.single_mul_single,T.mono_mul,val_single]

def constant : T.E →+* T.Series where
  toFun := single T 0
  map_zero' := by apply ext; intro n; simp [coeff_single]
  map_one' := by
    apply val_injective
    rw [val_single,map_one,T.mono_const,map_one]; rfl
  map_add' a b := by
    apply ext
    intro n
    simp only [coeff_add,coeff_single]
    split <;> simp
  map_mul' a b := by rw [single_mul,zero_add,zpow_zero,AlgEquiv.one_apply]

theorem coeff_const (a n) : coeff T (constant T a) n = if n = 0 then a else 0 :=
  coeff_single ..

theorem coeff_one (n) : coeff T 1 n = if n = 0 then 1 else 0 := by
  rw [← map_one (constant T),coeff_const]

end Series
end Twins
end
end FreeCenter
