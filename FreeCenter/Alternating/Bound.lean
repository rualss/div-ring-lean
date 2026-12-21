module

public import FreeCenter.Alternating.Basis

/-! A bounded subgroup of units fixes a factor vertex, `base:tree`.
Direct proof by shortening a common length bound using the two
possible initial sides of the longest word. -/

@[expose] public section

namespace FreeCenter

open Amalgam MulOpposite

universe u v w

noncomputable section

namespace Alternating

variable {E : Type u} {R : Type v} [DivisionRing E] [Ring R] [Nontrivial R]
  (T : Alternating E R)

variable {n m : ℕ} {i : Bool} {x y : R}

theorem append_word (hx : x ∈ T.layer n) (hn : x ∉ T.ending n (startSide m i)) :
    x*T.word (m+1) i ∉ T.ending (n+m+1) (!i) := by
  induction m generalizing i with
  | zero =>
    rw [word,word,one_mul]
    exact T.grow hx hn (T.mem i) (T.outside _)
  | succ m ih =>
    have he : x ∉ T.ending n (startSide m (!i)) := by rwa [startSide_not]
    have hh := ih he
    rw [Bool.not_not] at hh
    rw [word,← mul_assoc]
    exact T.grow (T.mul_layer hx (T.word_height _ _).1) hh (T.mem _) (T.outside _)

/-- If the left factor has a longest word that can concatenate with
the specified initial side of the right factor, failure of growth
forces the latter component to be zero. -/
theorem restrict_end (hx : x ∈ T.layer n) (hn : x ∉ T.ending n i)
    (hy : y ∈ T.layer (m+1)) (h : x*y ∈ T.layer (n+m)) :
    y ∈ T.ending (m+1) (!(startSide m i)) := by
  let j := startSide m i
  obtain ⟨a,ha⟩ := T.peel _ j y hy
  by_cases hz : a = 0
  · rw [hz,map_zero,mul_zero,sub_zero] at ha
    exact ha
  have he := T.mul_end hx ha
  rw [mul_sub] at he
  have hh := sub_mem (T.le_ending _ _ h) he
  rw [sub_sub_cancel,← mul_assoc] at hh
  have h' := T.preserve hh (T.base_mem _ a⁻¹)
  rw [mul_assoc,← map_mul,mul_inv_cancel₀ hz,map_one,mul_one] at h'
  have hj : x ∉ T.ending n (startSide m j) := by rwa [startSide_invol]
  exact (T.append_word hx hj h').elim

omit [Nontrivial R] in
theorem side_le {x} (hx : x ∈ T.P.side i) : x ∈ T.ending 1 i := by
  simpa only [one_mul] using T.append (T.one_layer 0) hx

omit [Nontrivial R] in
theorem end_one {x} (hx : x ∈ T.ending 1 i) : x ∈ T.P.side i := by
  apply T.ending_induction (C := fun z => z ∈ T.P.side i) _ (zero_mem _)
    (fun _ _ => add_mem) (fun _ => neg_mem) hx
  intro a ha b hb
  rw [T.layer_zero] at ha
  exact mul_mem (T.P.le _ ha) hb

theorem side_inv {u : Rˣ} (hu : (u : R) ∈ T.P.side i) : (↑u⁻¹ : R) ∈ T.P.side i := by
  obtain ⟨a,ha,h,_⟩ := T.inverse _ _ hu u.ne_zero
  exact (show (↑u⁻¹ : R) = a from (Units.mul_right_inj u).mp
    (u.mul_inv.trans h.symm)) ▸ ha

theorem shrink {d : ℕ} {u : Rˣ} (hu : (u : R) ∈ T.P.side i)
    (hn : (u : R) ∉ T.ending 1 (!i))
    (hx : x ∈ T.layer (n+1)) (hi : x ∉ T.ending (n+1) i)
    (hy : y ∈ T.layer (d+1)) (hd : n+1 ≤ d)
    (h₁ : (u : R)*y ∈ T.layer (n+2)) (h₂ : x*y ∈ T.layer (n+2)) : y ∈ T.layer d := by
  have a := T.restrict_end (T.le_layer _ _ (T.side_le hu)) hn hy
    (T.mono (show n+2 ≤ 1+d by omega) h₁)
  have b := T.restrict_end hx hi hy (T.mono (show n+2 ≤ n+1+d by omega) h₂)
  rw [startSide_not,Bool.not_not] at a
  exact T.inter a b

/-- A sharp bound n+2 on a subgroup forces the longest words to start
and end on the same side. -/
theorem maximal_side {x : R} (h : x ∈ T.layer (n+2)) (hn : x ∉ T.layer (n+1))
    (hh : x*x ∈ T.layer (n+2)) :
    ∃ i, x ∈ T.ending (n+2) i ∧ startSide n i = !i := by
  have he : ∃ i, x ∉ T.ending (n+2) (!i) := by
    by_contra! h'
    exact hn (T.inter (h' false) (h' true))
  obtain ⟨i,hi⟩ := he
  have h₀ := T.restrict_end h hi h (T.mono (show n+2 ≤ n+2+(n+1) by omega) hh)
  rw [startSide_not,Bool.not_not,startSide] at h₀
  have hv : startSide n i = !i := by
    by_contra h'
    have h₁ : startSide n i = i := by cases i <;> simp_all
    rw [h₁] at h₀
    exact hi h₀
  rw [hv,Bool.not_not] at h₀
  exact ⟨i,h₀,hv⟩

theorem shorten_group {H : Subgroup Rˣ} (hb : ∀ g ∈ H, (g : R) ∈ T.layer (n+2))
    {h : Rˣ} (hh : h ∈ H) (hn : (h : R) ∉ T.layer (n+1)) :
    ∃ u : Rˣ, ∀ g ∈ H, (↑(MulAut.conj u⁻¹ g) : R) ∈ T.layer (n+1) := by
  obtain ⟨i,hi,hs⟩ := T.maximal_side (hb _ hh) hn (hb (h*h) (mul_mem hh hh))
  obtain ⟨u,hu,hx⟩ := T.shorten_side hi
  have huv := T.side_inv hu
  have he : (h : R)*u ∉ T.ending (n+1) i := by
    intro he
    have := T.le_layer _ _ (T.preserve he huv)
    rw [Units.mul_inv_cancel_right] at this
    exact hn this
  have ho : (u : R) ∉ T.ending 1 (!i) := by
    intro he
    have hk := T.inter (T.side_le hu) he
    rw [layer_zero] at hk
    obtain ⟨a,ha⟩ := T.as_base hk
    have ha' : a ≠ 0 := fun h => u.ne_zero (ha.symm.trans (h ▸ map_zero _))
    have hh := T.scale hx a⁻¹
    rw [mul_assoc,← ha,← map_mul,mul_inv_cancel₀ ha',map_one,mul_one] at hh
    exact hn hh
  refine ⟨u,fun g hg => ?_⟩
  let z := (↑u⁻¹ : R) * g
  have h₀ : z ∈ T.layer (n+3) := by
    rw [show n+3=1+(n+2) by omega]
    exact T.mul_layer (T.le_layer _ _ (T.side_le huv)) (hb _ hg)
  have h₁ : (u : R)*z ∈ T.layer (n+2) := by
    rw [show (u : R)*z = g from Units.mul_inv_cancel_left u _]
    exact hb _ hg
  have h₂ : (h : R)*u*z ∈ T.layer (n+2) := by
    unfold z
    rw [mul_assoc,Units.mul_inv_cancel_left]
    exact hb (h*g) (mul_mem hh hg)
  have h₃ := T.shrink hu ho hx he h₀ (by omega) h₁ h₂
  have h₄ := T.shrink hu ho hx he h₃ le_rfl h₁ h₂
  have h₅ := T.restrict_end hx he h₄ (T.mono (show n+2 ≤ n+1+n by
    have ha : n ≠ 0 := fun hn => by
      subst n
      cases i <;> contradiction
    omega) h₂)
  rw [hs,Bool.not_not] at h₅
  rw [MulAut.conj_apply,inv_inv,Units.val_mul,Units.val_mul]
  exact T.le_layer _ i (T.preserve h₅ hu)

theorem bound_one {H : Subgroup Rˣ} (hb : ∀ g ∈ H, (g : R) ∈ T.layer 1) :
    ∃ i, ∀ g ∈ H, (g : R) ∈ T.P.side i := by
  by_cases h : ∀ g ∈ H, (g : R) ∈ T.ending 1 false
  · exact ⟨false,fun g hg => T.end_one (h g hg)⟩
  push Not at h
  obtain ⟨x,hx,he⟩ := h
  exact ⟨true,fun g hg => T.end_one (T.restrict_end (n := 1) (m := 0) (i := false) (hb _ hx) he (hb _ hg)
    (hb (x*g) (mul_mem hx hg)))⟩

/-- `base:tree` in the required quadratic amalgam. The unit u
specifies the vertex represented by the coset uBᵢˣ. -/
theorem bounded (H : Subgroup Rˣ) (n : ℕ) (hb : ∀ g ∈ H, (g : R) ∈ T.layer n) :
    ∃ (i : Bool) (u : Rˣ), ∀ g ∈ H, (↑(MulAut.conj u⁻¹ g) : R) ∈ T.P.side i := by
  suffices hh : ∀ m (K : Subgroup Rˣ), (∀ g ∈ K, (g : R) ∈ T.layer (m+1)) →
      ∃ (i : Bool) (u : Rˣ), ∀ g ∈ K, (↑(MulAut.conj u⁻¹ g) : R) ∈ T.P.side i from
    hh n H (fun g hg => T.mono (Nat.le_succ _) (hb _ hg))
  intro m
  induction m with
  | zero =>
    intro K hk
    obtain ⟨i,hi⟩ := T.bound_one hk
    exact ⟨i,1,fun g hg => by simpa using hi g hg⟩
  | succ m ih =>
    intro K hk
    by_cases h : ∀ g ∈ K, (g : R) ∈ T.layer (m+1)
    · exact ih K h
    push Not at h
    obtain ⟨x,hx,he⟩ := h
    obtain ⟨u,hu⟩ := T.shorten_group hk hx he
    let B := K.map (MulAut.conj u⁻¹).toMonoidHom
    obtain ⟨j,v,hv⟩ := ih B (by rintro _ ⟨g,hg,rfl⟩; exact hu g hg)
    refine ⟨j,u*v,fun g hg => ?_⟩
    rw [mul_inv_rev,map_mul,MulAut.mul_apply]
    exact hv _ ⟨g,hg,rfl⟩

end Alternating
end
end FreeCenter
