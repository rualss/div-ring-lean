module

public import FreeCenter.Series.Basic
public import Mathlib.Data.Int.Interval

/-! Skew coefficients and t-adic order for `aux:series`, `aux:embedding`
and `lem:density`, lines 1256–1293. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


namespace Series


variable {T} {m n : ℤ} {x y : T.Series}

theorem coeff_sub (x y : T.Series) (m) : coeff T (x-y) m = coeff T x m - coeff T y m :=
  map_sub (entry T m) x y
theorem coeff_neg (x : T.Series) (m) : coeff T (-x) m = -coeff T x m :=
  map_neg (entry T m) x

theorem coeff_single_mul (x : T.Series) (n a m) :
    coeff T (single T n a * x) m = a * (T.σ ^ n) (coeff T x (m-n)) := by
  apply T.mono_inj m
  rw [← val_coeff,map_mul,val_single,HahnSeries.coeff_single_mul,val_coeff,T.mono_mul,
    add_sub_cancel]

theorem coeff_mul_single (x : T.Series) (n a m) :
    coeff T (x * single T n a) m = coeff T x (m-n) * (T.σ ^ (m-n)) a := by
  apply T.mono_inj m
  rw [← val_coeff,map_mul,val_single,HahnSeries.coeff_mul_single,val_coeff,T.mono_mul,
    sub_add_cancel]

theorem const_mul (x : T.Series) (a m) : coeff T (constant T a * x) m = a * coeff T x m := by
  change coeff T (single T 0 a * x) m = _
  rw [coeff_single_mul,sub_zero,zpow_zero,AlgEquiv.one_apply]

theorem mul_const (x : T.Series) (a m) :
    coeff T (x * constant T a) m = coeff T x m * (T.σ ^ m) a := by
  change coeff T (x * single T 0 a) m = _
  rw [coeff_mul_single,sub_zero]

/-- At zero we use the harmless default value 0 for ord. Bounds at
zero are always expressed by AtLeast. -/
def ord (x : T.Series) := (val T x).order

def AtLeast (m : ℤ) (x : T.Series) : Prop := ∀ n : ℤ, n < m → coeff T x n = 0

theorem ord_bound (x : T.Series) : AtLeast (ord x) x := by
  intro n hn
  apply T.mono_inj n
  rw [← val_coeff, T.mono_zero]
  exact HahnSeries.coeff_eq_zero_of_lt_order hn

theorem leading_ne (h : x ≠ 0) : coeff T x (ord x) ≠ 0 := by
  intro he
  apply h
  apply val_injective
  rw [map_zero,← HahnSeries.coeff_order_eq_zero]
  unfold ord at he
  rw [val_coeff,he,T.mono_zero]

theorem atLeast_iff (hx : x ≠ 0) : AtLeast m x ↔ m ≤ ord x :=
  ⟨fun h => le_of_not_gt fun he => leading_ne hx (h _ he),
    fun h _ hj => ord_bound x _ (lt_of_lt_of_le hj h)⟩

theorem AtLeast.zero (T : Twins.{u} k) (m) : AtLeast m (0 : T.Series) :=
  fun _ _ => coeff_zero ..

theorem AtLeast.mono (h : AtLeast m x) (hn : n ≤ m) : AtLeast n x :=
  fun _ hl => h _ (lt_of_lt_of_le hl hn)

theorem AtLeast.add (h : AtLeast m x) (h' : AtLeast m y) : AtLeast m (x+y) :=
  fun n hn => by rw [coeff_add,h _ hn,h' _ hn,add_zero]

theorem AtLeast.neg (h : AtLeast m x) : AtLeast m (-x) :=
  fun n hn => by rw [coeff_neg,h _ hn,neg_zero]

theorem AtLeast.sub (h : AtLeast m x) (h' : AtLeast m y) : AtLeast m (x-y) :=
  fun n hn => by rw [coeff_sub,h _ hn,h' _ hn,sub_self]

theorem AtLeast.succ (h : AtLeast m x) (he : coeff T x m = 0) : AtLeast (m+1) x := by
  intro n hn
  by_cases e : n = m
  · exact e.symm ▸ he
  exact h _ (by omega)

theorem AtLeast.eq_ord (h : AtLeast m x) (he : coeff T x m ≠ 0) : ord x = m := by
  have hn : x ≠ 0 := fun hx => he (hx ▸ coeff_zero ..)
  apply le_antisymm _ ((atLeast_iff hn).mp h)
  exact le_of_not_gt (fun hl => he (ord_bound x _ hl))

theorem ord_mul (hx : x ≠ 0) (hy : y ≠ 0) : ord (x*y) = ord x + ord y := by
  have hi := val_injective T
  simp only [ord,map_mul,HahnSeries.order_mul ((map_ne_zero_iff _ hi).mpr hx)
    ((map_ne_zero_iff _ hi).mpr hy)]

theorem AtLeast.mul (h : AtLeast m x) (h' : AtLeast n y) : AtLeast (m+n) (x*y) := by
  by_cases hx : x = 0
  · rw [hx,zero_mul]; exact .zero _ _
  by_cases hy : y = 0
  · rw [hy,mul_zero]; exact .zero _ _
  rw [atLeast_iff (mul_ne_zero hx hy),ord_mul hx hy]
  exact add_le_add ((atLeast_iff hx).mp h) ((atLeast_iff hy).mp h')

theorem single_bound (T : Twins.{u} k) (n a) : AtLeast n (single T n a) :=
  fun _ h => by rw [coeff_single,ite_eq_right h.ne]

theorem ord_single (n) {a : T.E} (ha : a ≠ 0) : ord (single T n a) = n :=
  (single_bound T n a).eq_ord (by simpa only [coeff_single,↓reduceIte] using ha)

theorem one_bound (T : Twins.{u} k) : AtLeast 0 (1 : T.Series) :=
  fun _ h => by rw [coeff_one,ite_eq_right h.ne]

theorem ord_one (T : Twins.{u} k) : ord (1 : T.Series) = 0 :=
  (one_bound T).eq_ord (by rw [coeff_one,ite_eq_left rfl]; exact one_ne_zero)

theorem separated (h : ∀ m : ℕ, AtLeast (m : ℤ) x) : x = 0 := by
  apply ext
  intro n
  rw [coeff_zero]
  exact h (n.natAbs+1) _ (by omega)

/-- Every coefficient function with a lower bound is realized. -/
theorem of_coeff (f : ℤ → T.E) (m : ℤ) (hf : ∀ i < m, f i = 0) :
    ∃ x : T.Series, ∀ n, coeff T x n = f n := by
  let g (i) := T.mono i (f i)
  have hg : BddBelow (Function.support g) := by
    refine ⟨m,fun i hi => le_of_not_gt ?_⟩
    intro ht
    exact hi (by simp [g,hf i ht])
  let y : HahnSeries ℤ T.D := ⟨g,hg.isWF.isPWO⟩
  let x : T.seriesRing := ⟨y,fun n => ⟨f n,rfl⟩⟩
  exact ⟨x,fun n => T.mono_inj n (val_coeff T x n).symm⟩

end Series
end Twins
end
end FreeCenter
