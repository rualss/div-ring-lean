module

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Algebra.Group.Conj

/-! The free group tree for `rem:L537`. The four-point inequality and
escape of powers will control supports in the skew group ring. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


open FreeGroup

variable {α : Type*} [DecidableEq α]

local notation "Word" => List (α × Bool)

private def gap (x y : Word) : ℕ := norm ((mk x)⁻¹ * mk y)

private theorem norm_word {x : Word} (h : IsReduced x) : norm (mk x) = x.length := by
  rw [norm, toWord_mk, h.reduce_eq]

private theorem gap_le (x y : Word) : gap x y ≤ x.length + y.length := by
  unfold gap
  apply (norm_mul_le _ _).trans
  rw [norm_inv_eq]
  exact Nat.add_le_add norm_mk_le norm_mk_le

private theorem gap_cons {x y : Word} (a : α × Bool) :
    gap (a :: x) (a :: y) = gap x y := by
  unfold gap
  rw [show mk (a :: x) = mk [a] * mk x by rw [mul_mk]; rfl,
      show mk (a :: y) = mk [a] * mk y by rw [mul_mk]; rfl, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left]

private theorem separate {x y : Word} {a b : α × Bool} (hx : IsReduced (a :: x))
    (hy : IsReduced (b :: y)) (hab : a ≠ b) :
    gap (a :: x) (b :: y) = (a :: x).length + (b :: y).length := by
  let c := (a.1, !a.2)
  have hc : IsReduced [c,b] := by
    refine isReduced_cons_cons.mpr ⟨?_, .singleton⟩
    change a.1 = b.1 → (!a.2) = b.2
    intro he
    have hn : a.2 ≠ b.2 := fun h => hab (Prod.ext he h)
    cases h₁ : a.2 <;> cases h₂ : b.2 <;> simp_all
  have hr : IsReduced (invRev (a :: x)) := by
    rw [isReduced_iff_reduce_eq, reduce_invRev, hx.reduce_eq]
  have hs : invRev (a :: x) = invRev x ++ [c] := by simp [invRev,c]
  have ht : IsReduced (invRev (a :: x) ++ b :: y) := by
    rw [hs] at hr ⊢
    have hc' : IsReduced ([c] ++ b :: y) :=
      IsReduced.append_overlap (L₁ := [c]) (L₂ := [b]) (L₃ := y) hc hy (by simp)
    exact IsReduced.append_overlap hr hc' (by simp)
  rw [gap, inv_mk, mul_mk, norm_word ht, List.length_append, invRev_length]

private theorem fork {x y z : Word} (hx : IsReduced x) (hy : IsReduced y) (hz : IsReduced z) :
    gap x y + z.length ≤ max (gap x z + y.length) (gap z y + x.length) := by
  induction x generalizing y z with
  | nil =>
    have hy' : gap [] y = y.length := by simp [gap, norm_word hy]
    have hz' : gap [] z = z.length := by simp [gap, norm_word hz]
    omega
  | cons a x ih =>
    have hb := gap_le (a::x) y
    cases z with
    | nil =>
      have he : gap (a::x) [] = (a::x).length := by change norm ((mk (a::x))⁻¹ * 1) = _; rw [mul_one,norm_inv_eq,norm_word hx]
      rw [List.length_nil]
      omega
    | cons c z =>
      by_cases ha : a = c
      · subst c
        cases y with
        | nil =>
          have he : gap (a::x) [] = (a::x).length := by change norm ((mk (a::x))⁻¹ * 1) = _; rw [mul_one,norm_inv_eq,norm_word hx]
          have he' : gap (a::z) [] = (a::z).length := by change norm ((mk (a::z))⁻¹ * 1) = _; rw [mul_one,norm_inv_eq,norm_word hz]
          omega
        | cons b y =>
          by_cases h : a = b
          · subst b
            have hi := ih (y := y) (z := z) (hx.infix ⟨[a],[],by simp⟩)
              (hy.infix ⟨[a],[],by simp⟩) (hz.infix ⟨[a],[],by simp⟩)
            simp only [gap_cons,List.length_cons]
            omega
          have he := separate hz hy h
          omega
      have he := separate hx hz ha
      omega

private theorem rooted (x y z : FreeGroup α) :
    norm (x * y⁻¹) + norm z ≤
      max (norm (x * z⁻¹) + norm y) (norm (z * y⁻¹) + norm x) := by
  have h := fork (isReduced_toWord (x := x⁻¹)) (isReduced_toWord (x := y⁻¹))
    (isReduced_toWord (x := z⁻¹))
  change gap _ _ + norm z⁻¹ ≤ max (gap _ _ + norm y⁻¹) (gap _ _ + norm x⁻¹) at h
  simpa only [gap,mk_toWord,inv_inv,norm_inv_eq] using h

/-- The four-point inequality for the right invariant word metric. -/
theorem four_norm (x y z w : FreeGroup α) :
    norm (x * y⁻¹) + norm (z * w⁻¹) ≤
      max (norm (x * z⁻¹) + norm (y * w⁻¹)) (norm (z * y⁻¹) + norm (x * w⁻¹)) := by
  simpa only [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] using
    rooted (x * w⁻¹) (y * w⁻¹) (z * w⁻¹)

theorem power_bound (x : FreeGroup α) (hx : x ≠ 1) (n : ℕ) : n+1 ≤ norm (x^(n+1)) := by
  have hn : reduceCyclically x.toWord ≠ [] := by
    intro he
    have h := congrArg mk (reduceCyclically.conj_conjugator_reduceCyclically x.toWord)
    rw [he, ← mul_mk, ← mul_mk, ← inv_mk, mk_toWord] at h
    exact hx (by simpa only [show mk ([] : Word) = 1 from rfl, mul_one, mul_inv_cancel] using h.symm)
  have hh : (n+1) * 1 ≤ (n+1) * (reduceCyclically x.toWord).length :=
    Nat.mul_le_mul_left _ (List.length_pos_iff.mpr hn)
  rw [norm, toWord_pow, reduceCyclically.reduce_flatten_replicate_succ isReduced_toWord]
  simp
  omega


/-- Only these features of the right action on a tree are needed
for the column algorithm. -/
structure TreeDistance (G : Type*) [Group G] where
  d : G → G → ℕ
  self : ∀ a, d a a = 0
  symm : ∀ a b, d a b = d b a
  right : ∀ a b g, d (a*g) (b*g) = d a b
  four : ∀ x y z w, d x y + d z w ≤ max (d x z + d y w) (d z y + d x w)
  escape : ∀ x g, g ≠ 1 → ∀ n : ℕ, n < d (x * g^(n+1)) x

/-- All free groups, with any rank and basis. -/
def tree (G : Type*) [Group G] [IsFreeGroup G] : TreeDistance G := by
  classical
  let f := (IsFreeGroup.basis G).repr
  refine ⟨fun x y => norm (f x * (f y)⁻¹), fun a => by simp, ?_, ?_,
    fun x y z w => four_norm (f x) (f y) (f z) (f w), ?_⟩
  · intro a b
    simpa only [mul_inv_rev, inv_inv] using (norm_inv_eq (x := f a * (f b)⁻¹)).symm
  · intro a b g
    simp only [_root_.map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  · intro x g hg n
    have hn : f x * f g * (f x)⁻¹ ≠ 1 := by
      intro he
      apply hg
      apply f.injective
      rw [_root_.map_one]
      apply mul_left_cancel (a := f x)
      rw [mul_one, ← mul_inv_eq_one]
      exact he
    rw [_root_.map_mul, map_pow]
    have he : f x * f g ^ (n + 1) * (f x)⁻¹ = (f x * f g * (f x)⁻¹) ^ (n + 1) :=
      conj_pow.symm
    rw [he]
    exact power_bound _ hn n

end Hughes
end
end FreeCenter
