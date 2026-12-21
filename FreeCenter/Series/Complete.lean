module

public import FreeCenter.Series.Order

/-! Completeness for increasing orders and recursive lifting of
additive equations in `aux:series` and `lem:density`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


namespace Series


variable {T} {m n : ℤ} {x y : T.Series}

/-- A sequence whose errors vanish one coefficient at a time has a
limit with the corresponding error bounds. -/
theorem complete (s : ℤ) (x : ℕ → T.Series)
    (h : ∀ n : ℕ, AtLeast (s+n) (x (n+1) - x n)) :
    ∃ z, ∀ n : ℕ, AtLeast (s+n) (z - x n) := by
  let f (i : ℤ) := coeff T (x ((i-s).toNat+1)) i
  have he (n j : ℕ) (h₁ : n ≤ j) (i : ℤ) (hi : i < s+n) : coeff T (x j) i = coeff T (x n) i := by
    induction j,h₁ using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have hh := h j i (by omega)
      rw [coeff_sub,sub_eq_zero] at hh
      exact hh.trans ih
  have hf (n : ℕ) (i : ℤ) (hi : i < s+n) : f i = coeff T (x n) i := by
    rcases le_total n ((i-s).toNat+1) with hn | hn
    · exact he _ _ hn _ hi
    · exact (he _ _ hn i (by omega)).symm
  have hm (i : ℤ) (hi : i < min s (ord (x 0))) : f i = 0 := by
    rw [hf 0 _ (by omega)]
    exact ord_bound _ _ (by omega)
  obtain ⟨z,hz⟩ := of_coeff (T := T) f _ hm
  exact ⟨z,fun n i hi => by rw [coeff_sub,hz,hf n i hi,sub_self]⟩

/-- An additive equation solvable at each successive coefficient.
Start at degree s, preserving any prescribed lower entries. -/
theorem correct (F : T.Series →+ T.Series) (s : ℤ)
    (hf : ∀ n z, AtLeast n z → AtLeast n (F z))
    (hs : ∀ i ≥ s, ∀ b : T.E, ∃ a : T.E, coeff T (F (single T i a)) i = b)
    (a b : T.Series) (h : AtLeast s (b - F a)) :
    ∃ z, AtLeast s (z-a) ∧ F z = b := by
  choose c hc using hs
  let step (n : ℕ) (z : T.Series) :=
    single T (s+n) (c (s+n) (by omega) (coeff T (b-F z) (s+n)))
  let x : ℕ → T.Series := Nat.rec a (fun n z => z + step n z)
  have he (n) : x (n+1) = x n + step n (x n) := rfl
  have hx (n : ℕ) : AtLeast (s+n) (x (n+1)-x n) := by
    rw [he,add_sub_cancel_left]
    exact single_bound _ _ _
  have hr (n : ℕ) : AtLeast (s+n) (b - F (x n)) := by
    induction n with
    | zero => rw [Nat.cast_zero,add_zero]; exact h
    | succ n ih =>
      rw [he,map_add,← sub_sub,Nat.cast_succ,← add_assoc]
      apply (ih.sub (hf _ _ (single_bound _ _ _))).succ
      rw [coeff_sub,sub_eq_zero]
      exact (hc _ _ _).symm
  obtain ⟨z,hz⟩ := complete s x hx
  refine ⟨z,by simpa only [Nat.cast_zero,add_zero] using! hz 0,?_⟩
  apply ext
  intro i
  let j := (i-s).toNat + 1
  have hi : i < s + j := by unfold j; omega
  have hm := hf _ _ (hz j) _ hi
  have ht := hr j _ hi
  rw [map_sub,coeff_sub,sub_eq_zero] at hm
  rw [coeff_sub,sub_eq_zero] at ht
  exact hm.trans ht.symm

/-- Every series of order zero has a right inverse. -/
theorem inverse_order_zero (hx : x ≠ 0) (ho : ord x = 0) : ∃ y, x*y = 1 := by
  have hb : AtLeast 0 x := ho ▸ ord_bound x
  have hn : coeff T x 0 ≠ 0 := ho ▸ leading_ne hx
  let F : T.Series →+ T.Series := AddMonoidHom.mulLeft x
  have hf (i z) (h : AtLeast i z) : AtLeast i (F z) := by
    simpa only [zero_add] using! hb.mul h
  have hs (i : ℤ) (_ : i ≥ 0) (b : T.E) : ∃ a, coeff T (F (single T i a)) i = b := by
    refine ⟨(coeff T x 0)⁻¹*b,?_⟩
    change coeff T (x * _) i = b
    rw [coeff_mul_single,sub_self,zpow_zero,AlgEquiv.one_apply,mul_inv_cancel_left₀ hn]
  obtain ⟨z,_,he⟩ := correct F 0 hf hs 0 1 (by rw [map_zero,sub_zero]; exact one_bound _)
  exact ⟨z,he⟩

theorem single_ne {a : T.E} (ha : a ≠ 0) (i) : single T i a ≠ 0 := by
  intro he
  have := congrArg (fun z => coeff T z i) he
  rw [coeff_single,ite_eq_left rfl,coeff_zero] at this
  exact ha this

theorem unit_of_ne (hx : x ≠ 0) : IsUnit x := by
  let u := single T (-ord x) 1
  have hu : u ≠ 0 := single_ne one_ne_zero _
  have he : ord (x*u) = 0 := by
    rw [ord_mul hx hu,ord_single _ one_ne_zero,add_neg_cancel]
  obtain ⟨z,hz⟩ := inverse_order_zero (mul_ne_zero hx hu) he
  rw [mul_assoc] at hz
  have h : u*z*x = 1 := by
    apply mul_left_cancel₀ hx
    rw [← mul_assoc,hz,one_mul,mul_one]
  exact ⟨⟨x,u*z,hz,h⟩,rfl⟩

end Series

instance seriesDivision : DivisionRing T.Series :=
  DivisionRing.ofIsUnitOrEqZero fun _ => or_iff_not_imp_right.mpr Series.unit_of_ne

end Twins
end
end FreeCenter
