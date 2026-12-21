module

public import FreeCenter.Amalgam.Cost

/-! The induced filtration on coefficients of a column relation
(`base:cohn`). A basis coordinate is admitted on the first level at
which its nonzero image occurs. -/

@[expose] public section

namespace FreeCenter.Amalgam

open Matrix

variable {R : Type*} [Ring R] {n m : Type} {S : Subring R} {X Y : AddSubgroup (n → R)}

def VanishesAt (j : n) (X : AddSubgroup (n → R)) : Prop := ∀ x ∈ X, x j = 0

namespace VanishesAt

variable {j : n}

theorem sup (hx : VanishesAt j X) (hy : VanishesAt j Y) : VanishesAt j (X ⊔ Y) := by
  intro z hz
  obtain ⟨x, hx', y, hy', rfl⟩ := AddSubgroup.mem_sup.mp hz
  rw [Pi.add_apply, hx _ hx', hy _ hy', zero_add]

theorem extend_right (hx : VanishesAt j X) (S : Subring R) :
    VanishesAt j (extend S X) := by
  intro z hz
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, hx', a, _, rfl⟩ := hz
    rw [right_apply, hx _ hx', zero_mul]
  | zero => rfl
  | add x y _ _ h₁ h₂ => rw [Pi.add_apply, h₁, h₂, zero_add]
  | neg x _ h => rw [Pi.neg_apply, h, neg_zero]

theorem of_not {P : n → Prop} (hn : ¬ P j) : VanishesAt j (supported S P) :=
  fun _ hx => by_contra fun he => hn (hx _ he).1

end VanishesAt

variable [Fintype n] {T : Matrix m n R} {Z U : AddSubgroup (m → R)}

def Sends (T : Matrix m n R) (X : AddSubgroup (n → R)) (Y : AddSubgroup (m → R)) : Prop :=
  ∀ x ∈ X, T.mulVec x ∈ Y

namespace Sends

theorem sup (ht : Sends T X Z) (ht' : Sends T Y Z) : Sends T (X ⊔ Y) Z := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := AddSubgroup.mem_sup.mp hz
  rw [mulVec_add]
  exact Z.add_mem (ht x hx) (ht' y hy)

theorem mono (ht : Sends T X Z) (h : Z ≤ U) : Sends T X U := fun _ hx => h (ht _ hx)

theorem extend_right (ht : Sends T X Z) (S : Subring R) : Sends T (extend S X) (extend S Z) := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy, a, ha, rfl⟩ := hx
    rw [mulVec_right]
    exact mem_extend (ht _ hy) ha
  | zero => rw [mulVec_zero]; exact zero_mem _
  | add x y _ _ h₁ h₂ => rw [mulVec_add]; exact add_mem h₁ h₂
  | neg x _ h => rw [mulVec_neg]; exact neg_mem h

end Sends

namespace Pair

variable (P : Pair R) (T : Matrix m n R)

/-- Coefficients of newly admitted pure columns. -/
def purePart (d : ℕ) (i : Bool) :=
  supported (P.side i) fun j => P.Pure d i (T.col j)

/-- Coefficients of newly admitted mixed columns. -/
def mixedPart (d : ℕ) :=
  supported P.K fun j => P.Mixed d (T.col j)

def source : ℕ → AddSubgroup (n → R)
  | 0 => P.mixedPart T 0
  | d+1 => P.mixedPart T (d+1) ⊔
      ((extend (P.side false) (source d) ⊔ P.purePart T d false) ⊔
       (extend (P.side true) (source d) ⊔ P.purePart T d true))

def endSource : ℕ → Bool → AddSubgroup (n → R)
  | 0, _ => ⊥
  | d+1, i => extend (P.side i) (P.source T d) ⊔ P.purePart T d i

omit [Fintype n] in
theorem source_succ (d : ℕ) (i : Bool) :
    P.source T (d+1) = P.mixedPart T (d+1) ⊔
      (P.endSource T (d+1) i ⊔ P.endSource T (d+1) (!i)) := by
  cases i
  · rfl
  · exact congrArg (P.mixedPart T (d+1) ⊔ ·) (sup_comm _ _)

omit [Fintype n] in
theorem endSource_le (d : ℕ) (i : Bool) : P.endSource T d i ≤ P.source T d := by
  cases d with
  | zero => exact bot_le
  | succ d => rw [P.source_succ T d i]; exact le_sup_left.trans le_sup_right

omit [Fintype n] in
theorem source_mono : Monotone (P.source T) :=
  monotone_nat_of_le_succ fun d =>
    ((le_extend (P.side false) _).trans le_sup_left).trans (P.endSource_le T (d+1) false)

omit [Fintype n] in
theorem endSource_stable (d : ℕ) (i : Bool) : Stable (P.side i) (P.endSource T d i) := by
  cases d with
  | zero => exact Stable.bot _
  | succ d => exact (extend_stable _ _).sup (supported_stable _)

omit [Fintype n] in
theorem source_stable (d : ℕ) : Stable P.K (P.source T d) := by
  cases d with
  | zero => exact supported_stable _
  | succ d =>
    rw [P.source_succ T d false]
    exact (supported_stable _).sup
      (((P.endSource_stable _ _ _).restrict (P.le _)).sup
        ((P.endSource_stable _ _ _).restrict (P.le _)))

theorem sends_mixed (d : ℕ) : Sends T (P.mixedPart T d) (P.layer m d) :=
  fun _ hx => supported_image (P.layer_stable m d) (fun _ hj => hj.1) hx

theorem sends_end_step (d : ℕ) (i : Bool) (ht : Sends T (P.source T d) (P.layer m d)) :
    Sends T (P.endSource T (d+1) i) (P.endLayer m (d+1) i) :=
  (ht.extend_right _).sup
    (fun _ hx => supported_image (P.end_stable m (d+1) i) (fun _ hj => hj.1) hx)

theorem sends_source (d : ℕ) : Sends T (P.source T d) (P.layer m d) := by
  induction d with
  | zero => exact P.sends_mixed T 0
  | succ d ih =>
    rw [P.source_succ T d false]
    exact (P.sends_mixed _ _).sup (((P.sends_end_step _ _ _ ih).mono (P.end_le ..)).sup
      ((P.sends_end_step _ _ _ ih).mono (P.end_le ..)))

theorem sends_end (d : ℕ) (i : Bool) :
    Sends T (P.endSource T (d+1) i) (P.endLayer m (d+1) i) :=
  P.sends_end_step T d i (P.sends_source T d)

variable [Fintype m]

omit [Fintype n] in
theorem vanishes_source (d : ℕ) {j : n} (hj : 2*d+2 < P.cost (T.col j)) :
    VanishesAt j (P.source T d) := by
  induction d with
  | zero =>
    exact VanishesAt.of_not fun h => hj.not_ge (P.cost_mixed h).le
  | succ d ih =>
    have hv (i : Bool) : VanishesAt j (P.endSource T (d+1) i) :=
      ((ih (by omega)).extend_right _).sup
        (VanishesAt.of_not (fun h => by have := P.cost_pure h; omega))
    rw [P.source_succ T d false]
    apply VanishesAt.sup _ ((hv _).sup (hv _))
    exact VanishesAt.of_not fun h => hj.not_ge (P.cost_mixed h).le

omit [Fintype n] in
theorem vanishes_end (d : ℕ) (i : Bool) {j : n} (hj : 2*(d+1)+1 < P.cost (T.col j)) :
    VanishesAt j (P.endSource T (d+1) i) :=
  ((P.vanishes_source T d (j := j) (by omega)).extend_right _).sup
    (VanishesAt.of_not fun h => hj.not_ge (P.cost_pure h).le)

theorem source_exhaustion (x : n → R) (hx : ∀ j, x j ≠ 0 → T.col j ≠ 0) :
    ∃ d, x ∈ P.source T d := by
  classical
  apply P.reaches _ (P.source_mono T) (fun d i => le_sup_left.trans (P.endSource_le T (d+1) i))
  intro j hj
  obtain (⟨d, i, hp⟩ | ⟨d, hm⟩) := P.classify (hx j hj)
  · refine ⟨d+1, P.endSource_le T _ i ?_⟩
    exact (le_sup_right : P.purePart T d i ≤ P.endSource T (d+1) i) (supported_single hp)
  · cases d with
    | zero => exact ⟨0, supported_single hm⟩
    | succ d =>
      refine ⟨d+1, ?_⟩
      rw [P.source_succ T d false]
      exact (le_sup_left : P.mixedPart T (d+1) ≤ _) (supported_single hm)

end Pair
end FreeCenter.Amalgam
