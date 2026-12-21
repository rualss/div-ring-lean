module

public import FreeCenter.Amalgam.Words

/-! The alternating normal form in the amalgam over a division subring
(`base:cohn`). Coefficients in each positive length are a pair of finite
families, one for each possible final side. -/

@[expose] public section

namespace FreeCenter.Amalgam.Pair

universe u

variable {R : Type u} [Ring R] {P : Pair R} (b : ∀ i, P.FactorBasis i)

/-- Coordinates through length n. The constant term occurs only once. -/
@[reducible] def Coordinates : ℕ → Type u
  | 0 => P.K
  | n+1 => (Word b (n+1) false →₀ P.K) × (Word b (n+1) true →₀ P.K) × Coordinates n

noncomputable def expand : (n : ℕ) → Coordinates b n → Unit → R
  | 0, c, _ => (c : P.K)
  | n+1, c, a => combo b (n+1) false c.1 a + combo b (n+1) true c.2.1 a + expand n c.2.2 a

theorem expand_succ (n : ℕ) (u v c) : expand b (n+1) (u,v,c) =
    combo b (n+1) false u + combo b (n+1) true v + expand b n c := rfl

theorem expand_mem (n : ℕ) (c : Coordinates b n) : expand b n c ∈ P.layer Unit n := by
  induction n with
  | zero => exact P.mem_base.mpr (show (c : R) ∈ P.K from (c : P.K).prop)
  | succ n ih =>
    obtain ⟨u, v, t⟩ := c
    rw [expand_succ]
    exact add_mem (add_mem (combo_layers b _ _ _).1 (combo_layers b _ _ _).1)
      (P.layer_mono _ (Nat.le_succ n) (ih _))

variable [Nontrivial R]

theorem expand_surjective (n : ℕ) {x : Unit → R} (hx : x ∈ P.layer Unit n) :
    ∃ c : Coordinates b n, expand b n c = x := by
  induction n generalizing x with
  | zero =>
    exact ⟨(⟨_, P.mem_base.mp hx⟩ : P.K), by funext a; cases a; rfl⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := combo_span b (n+1) false x hx
    obtain ⟨v, hv⟩ := combo_span b (n+1) true x hx
    let l := combo b (n+1) false u
    let r := combo b (n+1) true v
    have hl : l ∈ P.endLayer Unit (n+1) false := (combo_layers b _ _ _).2 (by omega)
    have hr : r ∈ P.endLayer Unit (n+1) true := (combo_layers b _ _ _).2 (by omega)
    have ht : x - (l+r) ∈ P.layer Unit n := by
      rw [← P.end_inter false n]
      constructor
      · rw [add_comm l r, sub_add_eq_sub_sub]
        exact (P.endLayer Unit (n+1) false).sub_mem hv hl
      · rw [sub_add_eq_sub_sub]
        exact (P.endLayer Unit (n+1) true).sub_mem hu hr
    obtain ⟨t, he⟩ := ih ht
    exact ⟨(u,v,t), by rw [expand_succ, he]; exact add_sub_cancel ..⟩

theorem expand_injective (n : ℕ) : Function.Injective (expand b n) := by
  induction n with
  | zero => exact fun _ _ he => Subtype.ext (congrFun he ())
  | succ n ih =>
    have lead (u v c) :
        let x := expand b (n+1) (u,v,c)
        x - combo b (n+1) false u ∈ P.endLayer Unit (n+1) true ∧
        x - combo b (n+1) true v ∈ P.endLayer Unit (n+1) false := by
      rw [expand_succ]
      dsimp only
      constructor
      · rw [add_sub_right_comm, add_sub_cancel_left]
        exact add_mem ((combo_layers ..).2 n.succ_ne_zero)
          (P.le_end_succ _ _ _ (expand_mem b n c))
      · rw [add_sub_right_comm, add_sub_cancel_right]
        exact add_mem ((combo_layers ..).2 n.succ_ne_zero)
          (P.le_end_succ _ _ _ (expand_mem b n c))
    rintro ⟨u,v,c⟩ ⟨u',v',c'⟩ he
    have hu := lead u v c
    rw [he] at hu
    have e₁ : u = u' := leading_unique b hu.1 (lead u' v' c').1
    have e₂ : v = v' := leading_unique b hu.2 (lead u' v' c').2
    subst u' v'
    rw [expand_succ, expand_succ] at he
    rw [ih (add_left_cancel he)]

/-- Every element has unique left coordinates on alternating words at
every sufficiently large bound. Together with `combo_single`, this also
proves linear independence for arbitrary finite families. -/
theorem normal_form (x : R) :
    ∃ d : ℕ, ∀ n ≥ d, ∃! c : Coordinates b n, expand b n c () = x := by
  obtain ⟨d, hd⟩ := P.finite_height (fun _ : Unit => x)
  refine ⟨d, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := expand_surjective b n (P.layer_mono _ hn hd)
  refine ⟨c, congrFun hc (), fun t ht => expand_injective b n ?_⟩
  rw [hc]
  exact funext fun a => by cases a; exact ht

/-- The factor bases used for the normal form exist for every pair. -/
theorem has_normal_form (P : Pair R) :
    ∃ b : ∀ i, P.FactorBasis i, ∀ x : R, ∃ d : ℕ, ∀ n ≥ d,
      ∃! c : Coordinates b n, expand b n c () = x :=
  ⟨fun i => Classical.choice (P.factor_basis i), fun _ => normal_form _ _⟩

end FreeCenter.Amalgam.Pair
