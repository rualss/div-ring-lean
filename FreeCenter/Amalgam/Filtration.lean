module

public import FreeCenter.Amalgam.Separation

/-! The length and final-factor filtrations in the free product
(`base:cohn`). The intersection theorem is proved using additive
maps from the coproduct property. -/

@[expose] public section

namespace FreeCenter.Amalgam

variable {R : Type*} [Ring R] {n m : Type} {S : Subring R} {X : AddSubgroup (n → R)}

theorem Respects.zero_extend {d : (n → R) →+ (m → R)} (hd : Respects S d)
    (hx : ∀ x ∈ X, d x = 0) : ∀ x ∈ extend S X, d x = 0 := by
  intro x he
  induction he using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨y, hy, a, ha, rfl⟩ := hz
    rw [hd _ a ha, hx _ hy, zero_right]
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, zero_add]
  | neg y _ hy => rw [map_neg, hy, neg_zero]

theorem Respects.extend_mod {T : (n → R) →+ (m → R)} {g : (m → R) →+ (n → R)}
    (ht : Respects S T) (hg : Respects S g)
    {U : AddSubgroup (n → R)} (hu : Stable S U) (hx : ∀ x ∈ X, g (T x) - x ∈ U) :
    ∀ x ∈ extend S X, g (T x) - x ∈ U := by
  intro x he
  induction he using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨y, hy, a, ha, rfl⟩ := hz
    rw [ht _ _ ha, hg _ _ ha, ← sub_right]
    exact hu _ (hx _ hy) _ ha
  | zero => rw [map_zero, map_zero, sub_self]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add, map_add, ← sub_add_sub_comm]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg, map_neg, neg_sub_neg, ← neg_sub]; exact neg_mem hy

namespace Pair

variable (P : Pair R)

/-- Columns spanned by words of length at most d. -/
def layer (m : Type) : ℕ → AddSubgroup (m → R)
  | 0 => supported P.K fun _ => True
  | d + 1 => extend (P.side false) (layer m d) ⊔ extend (P.side true) (layer m d)

/-- Columns of height at most d in which maximal words can end on side i.
At zero there is no final factor. -/
def endLayer (m : Type) : ℕ → Bool → AddSubgroup (m → R)
  | 0, _ => ⊥
  | d+1, i => extend (P.side i) (P.layer m d)

theorem layer_succ (m : Type) (d : ℕ) (i : Bool) :
    P.layer m (d+1) = P.endLayer m (d+1) i ⊔ P.endLayer m (d+1) (!i) := by
  cases i
  · rfl
  · exact sup_comm _ _

theorem end_le (m : Type) (d : ℕ) (i : Bool) : P.endLayer m d i ≤ P.layer m d := by
  cases d with
  | zero => exact bot_le
  | succ d => rw [P.layer_succ m d i]; exact le_sup_left

theorem le_end_succ (m : Type) (d : ℕ) (i : Bool) :
    P.layer m d ≤ P.endLayer m (d+1) i := le_extend _ _

theorem layer_mono (m : Type) : Monotone (P.layer m) :=
  monotone_nat_of_le_succ fun d => (P.le_end_succ m d false).trans (P.end_le m _ false)

theorem end_mono (m : Type) (i : Bool) : Monotone (fun d => P.endLayer m d i) :=
  monotone_nat_of_le_succ fun d => (P.end_le m d i).trans (P.le_end_succ m d i)

theorem end_stable (m : Type) (d : ℕ) (i : Bool) : Stable (P.side i) (P.endLayer m d i) := by
  cases d with
  | zero => exact Stable.bot _
  | succ d => exact extend_stable _ _

theorem layer_stable (m : Type) (d : ℕ) : Stable P.K (P.layer m d) := by
  cases d with
  | zero => exact supported_stable _
  | succ d =>
    rw [P.layer_succ m d false]
    exact ((P.end_stable _ _ _).restrict (P.le _)).sup ((P.end_stable _ _ _).restrict (P.le _))

private theorem map_add_apply (p d : (m → R) →+ (n → R)) (y : m → R) :
    (d + p) y = d y + p y := rfl

variable [Fintype m] [DecidableEq m]

/-- A shear attached to a projection killing the i-ending part at level d
has zero correction on level d, and also on its opposite extension. -/
theorem correction_zero (i : Bool) (p d : (m → R) →+ (n → R))
    (h₀ : ∀ a, d (Pi.single a 1) = 0) (hg : Respects (P.side i) (d + p))
    (hd : Respects (P.side (!i)) d) (r : ℕ) (hp : ∀ y ∈ P.endLayer m r i, p y = 0) :
    (∀ y ∈ P.layer m r, d y = 0) ∧ (∀ y ∈ P.endLayer m (r+1) (!i), d y = 0) := by
  have he (r : ℕ) (h : ∀ y ∈ P.endLayer m r i, p y = 0) : ∀ y ∈ P.layer m r, d y = 0 := by
    induction r with
    | zero =>
      intro y hy
      have hy' (a) : y a ∈ P.K := by
        by_cases hn : y a = 0
        · rw [hn]; exact zero_mem _
        exact (hy a hn).2
      have e : y = ∑ a, (Pi.single a (1 : R) : m → R) ▷ y a := by
        simp only [single_right]
        funext a
        rw [Finset.sum_apply]
        exact (Fintype.sum_pi_single a y).symm
      rw [e, map_sum]
      exact Finset.sum_eq_zero fun a _ => by rw [hd _ _ (P.le _ (hy' a)), h₀, zero_right]
    | succ r ih =>
      have hz := ih (fun y hy => h y (P.end_mono _ i (Nat.le_succ _) hy))
      have hzg : ∀ y ∈ P.layer m r, (d + p) y = 0 := by
        intro y hy
        rw [map_add_apply, hz _ hy, h _ (P.le_end_succ _ r i hy), zero_add]
      intro y hy
      rw [P.layer_succ m r i] at hy
      obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hy
      have hg' := hg.zero_extend hzg u hu
      rw [map_add_apply, h u hu, add_zero] at hg'
      rw [map_add, hg', hd.zero_extend hz _ hv, zero_add]
  exact ⟨he r hp, hd.zero_extend (he r hp)⟩

omit [DecidableEq m] in
/-- The extension step of the weak algorithm. Source and target both use
right K-spaces, while the comparison is over the larger factor. -/
theorem reflect_extend [Nontrivial R] (i : Bool) (r : ℕ) {U : AddSubgroup (n → R)}
    (hX : Stable P.K X) (hu : Stable (P.side i) U) (hux : U ≤ X)
    (T : (n → R) →+ (m → R)) (ht : ∀ a, Respects (P.side a) T)
    (hT : ∀ x ∈ X, T x ∈ P.layer m r)
    (hr : ∀ x ∈ X, T x ∈ P.endLayer m r i → x ∈ U)
    (x : n → R) (hx : x ∈ extend (P.side i) X)
    (hy : T x ∈ P.endLayer m (r+1) (!i)) : x ∈ X := by
  classical
  obtain ⟨p, hp, him, hz, he⟩ := projection P.K P.div hX
    ((P.end_stable m r i).restrict (P.le i)) T (fun x a ha => ht i x a (P.le _ ha)) hr
  obtain ⟨d, h₀, hg, hd⟩ := P.separate i p hp
  obtain ⟨h₁, h₂⟩ := P.correction_zero i p d h₀ hg hd r hz
  have e (y) (uy : y ∈ X) : (d + p) (T y) - y ∈ U := by
    rw [map_add_apply, h₁ _ (hT _ uy), zero_add]
    exact he _ uy
  have h := (ht i).extend_mod hg hu e x hx
  rw [map_add_apply, h₂ _ hy, zero_add] at h
  have hm := X.sub_mem (him (T x)) (hux h)
  rwa [sub_sub_cancel] at hm

omit [DecidableEq m] in
/-- Words ending on distinct sides intersect precisely one layer below. -/
theorem end_inter [Nontrivial R] (i : Bool) (r : ℕ) :
    P.endLayer m (r+1) i ⊓ P.endLayer m (r+1) (!i) = P.layer m r := by
  refine le_antisymm ?_ (le_inf (P.le_end_succ ..) (P.le_end_succ ..))
  intro x hx
  exact P.reflect_extend i r (P.layer_stable m r) (P.end_stable m r i) (P.end_le ..)
    (AddMonoidHom.id _) (fun _ _ _ _ => rfl) (fun _ hy => hy) (fun _ _ hy => hy) x hx.1 hx.2

end Pair
end FreeCenter.Amalgam
