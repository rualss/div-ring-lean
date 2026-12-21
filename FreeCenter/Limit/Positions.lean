module

public import FreeCenter.Limit.Place

/-! The global point embeddings p[m], the common copy of K, the
two centered unions and the endpoint reserves in `con:segments`,
`aux:reserve`, and `prop:limit`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I)

def atZero := (L.even.atLevel 0).comp I.point
def pt (i : ℤ) := (L.σ ^ i).toAlgHom.comp L.atZero.e
def base := L.atZero.e.comp S.F.e

theorem atZero_apply (x) : L.atZero.e x = L.place 0 ((I.W 0).pt 0 x) := by
  rw [place_zero,← I.point_eq]
  rfl

theorem pt_zero (x) : L.pt 0 x = L.atZero.e x := by
  simp only [pt,zpow_zero, AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.one_apply]

theorem shift_pt (i j : ℤ) (x) : (L.σ^i) (L.pt j x) = L.pt (i+j) x := by
  simp only [pt,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,shift_add]

theorem sigma_pt (i : ℤ) (x) : L.σ (L.pt i x) = L.pt (i+1) x := by
  rw [add_comm,← shift_pt,zpow_one]

theorem tau_pt (i : ℤ) (x) : L.τ (L.pt i x) = L.pt (-i) (S.P.θ x) := by
  simp only [pt,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,tau_shift,L.atZero.theta]

theorem place_pt (n j : ℕ) (hj : j ≤ n) (x) :
    L.place n ((I.W n).pt j x) = L.pt j x := by
  induction n generalizing j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [Int.ofNat_zero,pt_zero,atZero_apply]
  | succ n ih =>
    cases j with
    | zero => rw [← (I.faces n).left 0 (Nat.zero_le _),place_left,ih 0 (Nat.zero_le _)]
    | succ j =>
      have h := Nat.le_of_succ_le_succ hj
      rw [← (I.faces n).right j h,place_right,ih j h,sigma_pt,Nat.cast_succ]

theorem interval_pt (i : ℤ) (n j : ℕ) (hj : j ≤ n) (x) :
    L.interval i n ((I.W n).pt j x) = L.pt (i+j) x := by
  rw [interval,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,place_pt _ _ _ hj,shift_pt]

/-- Reflection at the midpoint of the arbitrary translate [i,i+n]. -/
theorem reflpt (i : ℤ) (n j : ℕ) (_hj : j ≤ n) (x) :
    (L.σ ^ (i + (i + (n : ℤ)))) (L.τ (L.pt (i+j) x)) =
      L.pt (i+(i+n)-(i+j)) (S.P.θ x) := by
  rw [tau_pt,shift_pt,sub_eq_add_neg]

theorem fixed_base (x) : L.σ (L.base x) = L.base x := by
  have he := congrArg (L.place 1) (I.fixed x)
  rw [place_pt _ _ _ (by decide),place_pt _ _ _ le_rfl,Nat.cast_zero,Nat.cast_one,pt_zero] at he
  change L.σ (L.atZero.e (S.F.e x)) = _
  rw [← pt_zero,sigma_pt,zero_add,← he]
  rfl

theorem shift_fixed {x : L.E} (hx : L.σ x = x) (m : ℤ) : (L.σ ^ m) x = x := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero,AlgEquiv.one_apply]
  | succ n ih => rw [zpow_add_one,AlgEquiv.mul_apply,hx,ih]
  | pred n ih =>
    have he : L.σ⁻¹ x = x := (L.σ.symm_apply_eq).mpr hx.symm
    rw [zpow_sub_one,AlgEquiv.mul_apply,he,ih]

theorem pt_base (i : ℤ) (x) : L.pt i (S.F.e x) = L.base x := L.shift_fixed (L.fixed_base _) _

theorem base_c : umap L.base S.M.c = L.c := by
  rw [base,umap_comp,S.F.square,L.atZero.square]

theorem place_c (n) : umap (L.place n) (I.D n).c = L.c := by
  apply Units.ext
  rw [← (I.W n).square 0,umap_val,umap_val,L.place_pt _ _ (Nat.zero_le _),Nat.cast_zero,pt_zero]
  exact congrArg Units.val L.atZero.square

theorem interval_c (i n) : umap (L.interval i n) (I.D n).c = L.c := by
  rw [interval,umap_comp,L.place_c]
  exact Units.ext (L.shift_fixed L.sigma_c _)

theorem centered_even (n : ℕ) (x) : L.interval (-(n : ℤ)) (2*n) x = L.evenMap n x := by
  rw [interval,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,place_even,← shift_add,
    neg_add_cancel,zpow_zero,AlgEquiv.one_apply]

theorem centered_odd (n : ℕ) (x) : L.interval (-(n : ℤ)) (2*n+1) x = L.oddCenter n x := by
  rw [interval,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,place_odd,← shift_add,neg_add_cancel,
    zpow_zero,AlgEquiv.one_apply]

/-- Every element occurs in a centered finite interval. -/
theorem coverage (x : L.E) : ∃ n : ℕ, ∃ y, L.interval (-(n : ℤ)) (2*n) y = x := by
  obtain ⟨n,y,hy⟩ := L.even.cover_even x
  exact ⟨n,y,(L.centered_even n y).trans hy⟩

/-- The remaining reserve of pairs at the left endpoint is free over
the full interval without that endpoint, on every translate. -/
theorem left_reserve {I : Intervals S} (L : Limits I.toIntervalChain) (i : ℤ) (n : ℕ) : FreeLetters (L.interval (i+1) n)
    (fun p => L.pt i (Trans.pair (X := S.P) I.z n p)) := by
  have h := (freeLetters_map_iff (L.interval i (n+1)) _ _).mpr (I.spare n)
  have he : (L.interval i (n+1)).comp (I.edge n).right = L.interval (i+1) n :=
    AlgHom.ext (L.right_face _ _)
  rw [he] at h
  convert h using 1
  funext p
  simp only [Function.comp_apply,interval_pt _ _ _ _ (Nat.zero_le _),Nat.cast_zero,add_zero]

end Limits
end
end FreeCenter
