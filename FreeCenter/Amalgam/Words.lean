module

public import FreeCenter.Amalgam.FactorBasis

/-! Alternating words and their homogeneous components (`base:cohn`).
The recursive index records the final letter first. Coefficients multiply
the resulting word on the left. -/

@[expose] public section

namespace FreeCenter.Amalgam.Pair

universe u

variable {R : Type u} [Ring R] {P : Pair R} (b : ∀ i, P.FactorBasis i)

/-- The words of length n ending on side i. In degree zero use the
unique empty word. -/
@[reducible] def Word : ℕ → Bool → Type u
  | 0, _ => PUnit
  | n+1, i => (b i).α × Word n (!i)

def word : (n : ℕ) → (i : Bool) → Word b n i → R
  | 0, _, _ => 1
  | n+1, i, w => word n (!i) w.2 * (b i).e w.1

def rightHom (a : R) : (Unit → R) →+ (Unit → R) :=
  AddMonoidHom.mk' (· ▷ a) fun _ _ => add_right _ _ _

noncomputable section

/-- Linear combination of alternating words of fixed length and final
side, with finite support even for infinite factor bases. -/
def combo : (n : ℕ) → (i : Bool) → (Word b n i →₀ P.K) →+ (Unit → R)
  | 0, _ => AddMonoidHom.mk' (fun c _ => (c PUnit.unit : R)) (fun _ _ => rfl)
  | n+1, i =>
    (Finsupp.liftAddHom (fun a => (rightHom ((b i).e a)).comp (combo n (!i)))).comp
      Finsupp.curryAddEquiv.toAddMonoidHom

theorem combo_zero (i : Bool) (c : Word b 0 i →₀ P.K) :
    combo b 0 i c = fun _ => (c PUnit.unit : R) := rfl

theorem combo_succ (n : ℕ) (i : Bool) (c : (b i).α × Word b n (!i) →₀ P.K) :
    combo b (n+1) i c = ∑ a ∈ c.curry.support, (combo b n (!i) (c.curry a)) ▷ (b i).e a := by
  change Finsupp.liftAddHom _ c.curry = _
  rw [Finsupp.liftAddHom_apply]
  rfl

theorem combo_append (n : ℕ) (i : Bool) (a : (b i).α) (c : Word b n (!i) →₀ P.K) :
    combo b (n+1) i (Finsupp.curryAddEquiv.symm (Finsupp.single a c)) =
      (combo b n (!i) c) ▷ (b i).e a := by
  rw [combo, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply,
    Finsupp.liftAddHom_apply_single]
  rfl

/-- Check the order of every multiplier on individual basis entries. -/
theorem combo_single (n : ℕ) (i : Bool) (w : Word b n i) (r : P.K) :
    combo b n i (Finsupp.single w r) = fun _ => (r : R) * word b n i w := by
  induction n generalizing i with
  | zero =>
    cases w
    rw [combo_zero]
    funext a
    rw [Finsupp.single_eq_same]
    exact (mul_one _).symm
  | succ n ih =>
    obtain ⟨a, w⟩ := w
    have he := combo_append b n i a (Finsupp.single w r)
    rw [Finsupp.curryAddEquiv_symm_apply, Finsupp.uncurry_single, ih] at he
    rw [he]
    exact funext fun _ => mul_assoc _ _ _

theorem combo_layers (n : ℕ) (i : Bool) (c : Word b n i →₀ P.K) :
    combo b n i c ∈ P.layer Unit n ∧
      (n ≠ 0 → combo b n i c ∈ P.endLayer Unit n i) := by
  induction n generalizing i with
  | zero =>
    exact ⟨P.mem_base.mpr (c PUnit.unit).prop, fun hn => (hn rfl).elim⟩
  | succ n ih =>
    have h : combo b (n+1) i c ∈ P.endLayer Unit (n+1) i := by
      rw [combo_succ]
      exact AddSubgroup.sum_mem _ (fun j _ => mem_extend (ih _ _).1 ((b i).mem j))
    exact ⟨P.end_le _ _ _ h, fun _ => h⟩

/-- At each degree a nonzero combination of words ending in i is
independent even modulo the entire opposite side at that degree. -/
theorem combo_independent [Nontrivial R] (n : ℕ) (i : Bool) (c : Word b n i →₀ P.K)
    (h : combo b n i c ∈ P.endLayer Unit n (!i)) : c = 0 := by
  induction n generalizing i with
  | zero =>
    have he := AddSubgroup.mem_bot.mp h
    apply Finsupp.ext
    intro w
    cases w
    exact Subtype.ext (congrFun he ())
  | succ n ih =>
    change (b i).α × Word b n (!i) →₀ P.K at c
    rw [combo_succ] at h
    have ht := P.prefix_test (b i) (d := n) c.curry.support
      (fun a => combo b n (!i) (c.curry a)) (fun _ _ => (combo_layers ..).1) h
    apply Finsupp.ext
    rintro ⟨a, l⟩
    have ha : c.curry a = 0 := by
      by_cases hm : a ∈ c.curry.support
      · apply ih
        rw [Bool.not_not]
        exact ht a hm
      exact Finsupp.notMem_support_iff.mp hm
    exact DFunLike.congr_fun ha l

theorem combo_span [Nontrivial R] (n : ℕ) (i : Bool)
    (x : Unit → R) (hx : x ∈ P.layer Unit n) :
    ∃ c, x - combo b n i c ∈ P.endLayer Unit n (!i) := by
  induction n generalizing i x with
  | zero =>
    let a : P.K := ⟨_, P.mem_base.mp hx⟩
    refine ⟨Finsupp.single PUnit.unit a, ?_⟩
    rw [combo_single, endLayer, AddSubgroup.mem_bot, sub_eq_zero]
    funext j
    cases j
    exact (mul_one _).symm
  | succ n ih =>
    let Z := (combo b (n+1) i).range ⊔ P.endLayer Unit (n+1) (!i)
    have lo : P.layer Unit n ≤ Z := (P.le_end_succ Unit n _).trans le_sup_right
    have mul (y : Unit → R) (hy : y ∈ P.layer Unit n) (a : (b i).α) :
        y ▷ (b i).e a ∈ Z := by
      obtain ⟨c, hc⟩ := ih (!i) y hy
      rw [Bool.not_not] at hc
      have hm := (P.end_stable Unit n i) _ hc _ ((b i).mem a)
      rw [sub_right, ← combo_append] at hm
      have hz := lo (P.end_le _ _ _ hm)
      have hr : (combo b (n+1) i)
          (Finsupp.curryAddEquiv.symm (Finsupp.single a c)) ∈ Z :=
        (le_sup_left : (combo b (n+1) i).range ≤ Z) ⟨_, rfl⟩
      simpa only [sub_add_cancel] using Z.add_mem hz hr
    have hu : P.endLayer Unit (n+1) i ≤ Z := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨y, hy, a, ha, rfl⟩
      obtain ⟨s, c, hc⟩ := (b i).span a ha
      have ht := lo (P.layer_stable Unit n _ hy _ hc)
      have hs : (∑ j ∈ s, y ▷ (c j : R) ▷ (b i).e j) ∈ Z :=
        Z.sum_mem fun j _ => mul _ (P.layer_stable Unit n y hy _ (c j).prop) j
      have he : y ▷ (a - ∑ j ∈ s, (c j : R) * (b i).e j) +
          (∑ j ∈ s, y ▷ (c j : R) ▷ (b i).e j) = y ▷ a := by
        funext j
        simp only [Pi.add_apply, Finset.sum_apply, right_apply, mul_sub, Finset.mul_sum,
          mul_assoc, sub_add_cancel]
      rw [← he]
      exact Z.add_mem ht hs
    have hZ : P.layer Unit (n+1) ≤ Z := by
      rw [P.layer_succ Unit n i]
      exact sup_le hu le_sup_right
    obtain ⟨_, ⟨c, rfl⟩, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp (hZ hx)
    exact ⟨c, by rw [add_sub_cancel_left]; exact hz⟩

/-- The coefficient of each length-n word of one final type is unique,
even modulo the other type. -/
theorem leading_unique [Nontrivial R] {n : ℕ} {i : Bool} {x : Unit → R}
    {c d : Word b n i →₀ P.K}
    (hc : x - combo b n i c ∈ P.endLayer Unit n (!i))
    (hd : x - combo b n i d ∈ P.endLayer Unit n (!i)) : c = d := by
  have he := (P.endLayer Unit n (!i)).sub_mem hd hc
  rw [sub_sub_sub_cancel_left] at he
  apply sub_eq_zero.mp
  apply combo_independent b n i
  rwa [map_sub]

end
end FreeCenter.Amalgam.Pair
