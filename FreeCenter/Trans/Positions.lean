module

public import FreeCenter.Trans.Factors

/-! Movement of points for `prop:trans`, lines 1399–1416.
With σ moving points to the right, ts sends −d to d+1. For the
left-endpoint construction t⁻¹s sends −d to d−1. Number the
successive positions −d, d−1, −d+1, d−2, … by integers. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Trans


def pos (d : ℕ) (n : ℤ) := if n%2 = 0 then -(d:ℤ)+n/2 else (d:ℤ)-1-n/2

def stepPos (j : ℕ) (n : ℤ) := if (j:ℤ)%2 = n%2 then n+1 else n-1

theorem step_even {j : ℕ} (hj : j%2 = 0) (d : ℕ) (n : ℤ) :
    pos d (stepPos j n) = -(pos d n) - 1 := by
  unfold pos stepPos
  split_ifs <;> omega

theorem step_odd {j : ℕ} (hj : j%2 ≠ 0) (d : ℕ) (n : ℤ) :
    pos d (stepPos j n) = -(pos d n) := by
  unfold pos stepPos
  split_ifs <;> omega

def walk : List ℕ → ℤ → ℤ
  | [], j => j
  | i::l, j => stepPos i (walk l j)

def height (l : List ℕ) : ℤ := (l.map (fun i => if i % 2 = 0 then (1:ℤ) else -1)).sum

theorem walk_append (l r : List ℕ) (j) : walk (l++r) j = walk l (walk r j) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,walk,ih]

theorem walk_bounds (l : List ℕ) (j : ℤ) :
    j-l.length ≤ walk l j ∧ walk l j ≤ j+l.length := by
  induction l with
  | nil => simp [walk]
  | cons i l ih =>
    rw [walk,List.length_cons]
    unfold stepPos
    split <;> omega

theorem walk_exact (j : ℕ) : walk (List.range j) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ,walk_append,walk,walk,show stepPos j (↑(j+1)) = j by
      unfold stepPos; split <;> omega,ih]

/-- Every deletion leaves a strictly interior point. For short words
these points lie off the central support interval. -/
theorem inside {m j d : ℕ} {l : List ℕ} (hl : l.length < j) (hj : j < m)
    (hd : m < d) :
    let i := pos d (walk l j)
    (-(d:ℤ) < i ∧ i < -(d:ℤ)+m) ∨ ((d:ℤ)-m < i ∧ i < d) := by
  obtain ⟨ha,hb⟩ := walk_bounds l j
  unfold pos
  split <;> omega

end Trans

namespace Limits

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}
    (L : Limits I)

open FreeCenter.Trans

/-- With the conventions of lines 645–652 and 729–736 the first
reflection in line 1391 goes outside the interval on the left input. -/
theorem first_direction (d : ℕ) (x : S.P.E) :
    L.σ (L.τ (L.pt (-(d:ℤ)) x)) = L.pt ((d:ℤ)+1) (S.P.θ x) ∧
    (d:ℤ) < -( -(d:ℤ)) + 1 := by
  rw [tau_pt,sigma_pt,neg_neg]
  exact ⟨rfl,by omega⟩

theorem rho_site (j d : ℕ) (n : ℤ) (x : S.P.E) :
    ((L.twins.rho j : L.twins.R)*L.twins.i (L.pt (pos d n) x)) =
      L.twins.i (L.pt (pos d (stepPos j n))
        ((S.P.θ ^ (if j%2=0 then (1:ℤ) else -1)) x)) * ↑(L.twins.rho j) := by
  unfold Twins.rho
  split
  · next h =>
      rw [L.twins.exchange_rho_even,step_even h,zpow_one]
      have he : L.σ.symm (L.τ (L.pt (pos d n) x)) = L.pt (-pos d n-1) (S.P.θ x) := by
        apply L.σ.injective
        rw [AlgEquiv.apply_symm_apply,tau_pt,sigma_pt,sub_add_cancel]
      exact congrArg (fun a => L.twins.i a * ↑(L.twins.t⁻¹ * L.twins.s)) he
  · next h =>
      rw [L.twins.exchange_s_inv,step_odd h,zpow_neg_one]
      have he : L.τ.symm (L.pt (pos d n) x) = L.pt (-pos d n) (S.P.θ⁻¹ x) := by
        apply L.τ.injective
        rw [AlgEquiv.apply_symm_apply,tau_pt,neg_neg]
        exact congrArg (L.pt (pos d n)) (S.P.θ.apply_symm_apply x).symm
      exact congrArg (fun a => L.twins.i a * ↑L.twins.s⁻¹) he

theorem subword_site (l : List ℕ) (d : ℕ) (n : ℤ) (x : S.P.E) :
    (L.twins.subword l : L.twins.R)*L.twins.i (L.pt (pos d n) x) =
      L.twins.i (L.pt (pos d (walk l n)) ((S.P.θ ^ height l) x)) * ↑(L.twins.subword l) := by
  induction l with
  | nil => simp [Twins.subword,walk,height]
  | cons j l ih =>
    have hm : L.twins.subword (j::l) = L.twins.rho j * L.twins.subword l := rfl
    have hh : height (j::l) = (if j%2=0 then (1:ℤ) else -1) + height l := rfl
    rw [hm,Units.val_mul,mul_assoc,ih,← mul_assoc,L.rho_site,walk,hh,zpow_add,
      AlgEquiv.mul_apply,mul_assoc]

def inserted (d : ℕ) (W : ℕ → S.P.E) (j : ℕ) :=
  L.pt (pos d j) ((S.P.θ ^ (-height (List.range j))) (W j))

theorem site (d : ℕ) (W : ℕ → S.P.E) (l : List ℕ) (j : ℕ) :
    (L.twins.subword l : L.twins.R)*L.twins.i (L.inserted d W j) =
      L.twins.i (L.pt (pos d (walk l j)) ((S.P.θ ^ (height l - height (List.range j))) (W j))) *
        ↑(L.twins.subword l) := by
  rw [inserted,subword_site,sub_eq_add_neg,zpow_add,AlgEquiv.mul_apply]

theorem exact_site (d : ℕ) (W : ℕ → S.P.E) (j : ℕ) :
    (L.twins.omegaWord j : L.twins.R)*L.twins.i (L.inserted d W j) =
      L.twins.i (L.pt (-(d:ℤ)) (W j))*↑(L.twins.omegaWord j) := by
  rw [← Twins.subword_range,site,walk_exact,sub_self,zpow_zero,AlgEquiv.one_apply]
  simp [pos]

end Limits
end
end FreeCenter
