module

public import FreeCenter.Amalgam.Source
public import FreeCenter.FractionExistence

/-! The weak algorithm and the resulting rank splitting theorem for
amalgams of division rings over a division subring (`base:cohn`). -/

@[expose] public section

namespace FreeCenter.Amalgam.Pair

open Matrix

universe u

variable {R : Type u} [Ring R] {n m : Type} [Fintype n] [Fintype m]
  (P : Pair R) (T : Matrix m n R)

/-- If no improving pivot exists, a column combination containing a unit
at j cannot cost less than the original column j. -/
def Minimal : Prop :=
  ∀ j v, IsUnit (v j) → P.cost (T.col j) ≤ P.cost (T.mulVec v)

omit [Fintype m] [Fintype n] in
theorem end_old (d : ℕ) (i : Bool) : P.source T d ≤ P.endSource T (d+1) i :=
  (le_extend _ _).trans le_sup_left

/-- On mixed columns, a nonzero new coefficient is a unit pivot. -/
theorem remove_mixed (ht : P.Minimal T) {d : ℕ} {i : Bool}
    {x y : n → R} (hx : x ∈ P.mixedPart T d)
    (hy : ∀ j, P.Mixed d (T.col j) → y j = 0)
    (he : T.mulVec (x+y) ∈ P.endLayer m d i) : x = 0 := by
  funext j
  by_contra hn
  obtain ⟨hj, hk⟩ := hx j hn
  have hu : IsUnit ((x+y) j) := by
    rw [Pi.add_apply, hy j hj, add_zero]
    exact P.units false _ (P.le _ hk) hn
  have := (ht j _ hu).trans (P.cost_le_end he)
  rw [P.cost_mixed hj] at this
  omega

/-- A combination of pure columns landing in the preceding layer has
no newly admitted coordinates. -/
theorem remove_pure (ht : P.Minimal T) {d : ℕ} {i : Bool} {x y : n → R}
    (hx : x ∈ extend (P.side i) (P.source T d)) (hy : y ∈ P.purePart T d i)
    (he : T.mulVec (x+y) ∈ P.layer m d) : y = 0 := by
  funext j
  by_contra hn
  obtain ⟨hj, hk⟩ := hy j hn
  have hc := P.cost_pure hj
  have hz := P.vanishes_source T d (j := j) (by omega)
  have hu : IsUnit ((x+y) j) := by
    rw [Pi.add_apply, hz.extend_right _ _ hx, zero_add]
    exact P.units _ _ hk hn
  have := (ht j _ hu).trans (P.cost_le he)
  omega

/-- Strictness at a given level on the two final-factor subspaces. -/
def Reflects (d : ℕ) : Prop :=
  ∀ i x, x ∈ P.source T d → T.mulVec x ∈ P.endLayer m d i → x ∈ P.endSource T d i

variable [Nontrivial R]

theorem descend_end (ht : P.Minimal T) {d : ℕ} (hr : P.Reflects T d)
    {i : Bool} {x : n → R} (hx : x ∈ P.endSource T (d+1) i)
    (he : T.mulVec x ∈ P.layer m d) : x ∈ P.source T d := by
  obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hx
  have hv₀ := P.remove_pure T ht hu hv he
  rw [hv₀, add_zero] at he ⊢
  let L : (n → R) →+ (m → R) := AddMonoidHom.mk' T.mulVec T.mulVec_add
  exact P.reflect_extend i d (P.source_stable T d) (P.endSource_stable T d i)
    (P.endSource_le T d i) L (fun _ x a _ => mulVec_right _ x a)
    (P.sends_source T d) (hr i) _ hu (P.le_end_succ _ _ _ he)

/-- Strictness of a minimal column family. -/
theorem reflects (ht : P.Minimal T) (d : ℕ) : P.Reflects T d := by
  induction d with
  | zero =>
    intro i x hx he
    have hz : x = 0 := P.remove_mixed T ht hx (y := 0) (fun _ _ => rfl)
      (i := i) (by rwa [add_zero])
    exact AddSubgroup.mem_bot.mpr hz
  | succ d ih =>
    intro i x hx he
    rw [P.source_succ T d i] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hx
    have hzero (j : n) (hj : P.Mixed (d+1) (T.col j)) : v j = 0 := by
      have hc := P.cost_mixed hj
      have hz (l) := P.vanishes_end T d l (j := j) (by omega)
      exact ((hz _).sup (hz _)) _ hv
    have hu₀ := P.remove_mixed T ht hu hzero he
    rw [hu₀, zero_add] at he ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hv
    have ht' : T.mulVec b ∈ P.endLayer m (d+1) i := by
      rw [mulVec_add] at he
      simpa only [add_sub_cancel_left] using
        (P.endLayer m (d+1) i).sub_mem he (P.sends_end T d i a ha)
    have hl : T.mulVec b ∈ P.layer m d := by
      rw [← P.end_inter i d]
      exact ⟨ht', P.sends_end T d (!i) b hb⟩
    exact add_mem ha (P.end_old T d i (P.descend_end T ht ih hb hl))

theorem kernel_zero (ht : P.Minimal T) (d : ℕ) {x : n → R} (hx : x ∈ P.source T d)
    (he : T.mulVec x = 0) : x = 0 := by
  induction d with
  | zero =>
    exact AddSubgroup.mem_bot.mp (P.reflects T ht 0 false _ hx (he.symm ▸ zero_mem _))
  | succ d ih =>
    have hs := P.reflects T ht (d+1) false _ hx (he.symm ▸ zero_mem _)
    exact ih (P.descend_end T ht (P.reflects T ht d) hs (he.symm ▸ zero_mem _))

/-- The nonzero columns of a minimal family are right independent. -/
theorem reduced (ht : P.Minimal T) : ReducedColumns T := by
  classical
  intro v hv j hj i
  by_contra hn
  let x (a : n) := if T.col a = 0 then 0 else v a
  have hx : T.mulVec x = 0 := by
    rw [← hv]
    funext b
    change ∑ a, T b a * x a = ∑ a, T b a * v a
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : T.col a = 0
    · have h' : T b a = 0 := congrFun h b
      rw [h', zero_mul, zero_mul]
    rw [show x a = v a from ite_eq_right h]
  obtain ⟨d, hd⟩ := P.source_exhaustion T x (fun a ha he => ha (ite_eq_left he))
  have he := P.kernel_zero T ht d hd hx
  have hj' : T.col j ≠ 0 := fun h => hn (congrFun h i)
  exact hj ((show x j = v j from ite_eq_right hj').symm.trans (congrFun he _))

include P

/-- The rank splitting property using only the two factor division
rings, their common division subring, generation, and the coproduct law. -/
theorem rankSplit : RankSplit R := by
  apply rankSplit_of_pivots (fun _ _ => P.cost)
  intro m n _ _ A ha
  by_contra hn
  push Not at hn
  exact ha (P.reduced A hn)

/-- Full-matrix fractions, still allowing a noncentral common division
subring. -/
theorem exists_fraction :
    ∃ (D : Type u) (_ : DivisionRing D) (i : R →+* D), FullFraction i :=
  P.rankSplit.exists_fraction

end FreeCenter.Amalgam.Pair
