module

public import FreeCenter.Trans.Recipes

/-! Recursive expansion after the first missing factor in
`prop:trans`. Its constant terms are precisely the alternating
prefix rows. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : Intervals S}

namespace Limits

variable (L : Limits I.toIntervalChain)

open FreeCenter.Trans

variable {m n r s : ℕ}

def Supported (X : Bool → Fin n → L.twins.A) (m s : ℕ) : Prop :=
  ∀ b j l, l.Sublist (List.range m) →
    L.twins.rows b (X b) (L.twins.subword l) j ∈ L.ground s

theorem support_exists (X : Bool → Fin n → L.twins.A) (m) : ∃ s, L.Supported X m s := by
  let V := ⋃ (b : Bool) (j : Fin (n*2)),
    (fun l => L.twins.rows b (X b) (L.twins.subword l) j) '' {l | l ∈ (List.range m).sublists}
  have hv : V.Finite := Set.finite_iUnion (fun _ => Set.finite_iUnion
    (fun _ => List.finite_toSet _ |>.image _))
  obtain ⟨s,hs⟩ := L.finite_band hv
  exact ⟨s,fun b j l hl => hs (Set.mem_iUnion₂.mpr ⟨b,j,l,List.mem_sublists.mpr hl,rfl⟩)⟩

def factorsAt (r q : ℕ) (b : Bool) (l : List ℕ) :=
  L.twins.factors (L.inserted (r+1) (letters I r q b)) l

def remaining (X : Bool → Fin n → L.twins.A) (r : ℕ) (b : Bool)
    (l : List ℕ) (j k q : ℕ) (t : Fin (n*2)) :=
  L.twins.rows b (X b)
    ((L.twins.subword l : L.twins.R) * L.factorsAt r q b (List.range' j k)) t

def moved (r : ℕ) (b : Bool) (l : List ℕ) (j q : ℕ) :=
  L.pt (pos (r+1) (walk l j))
    ((S.P.θ ^ (height l - height (List.range j))) (letters I r q b j))

variable (X : Bool → Fin n → L.twins.A)

theorem remaining_succ (b : Bool) (l : List ℕ) (j k q : ℕ) (t : Fin (n*2)) :
    L.remaining X r b l j (k+1) q t = L.remaining X r b l (j+1) k q t +
      L.moved r b l j q * L.remaining X r b (l++[j]) (j+1) k q t := by
  simp only [remaining,factorsAt,List.range'_succ]
  rw [L.twins.develop _ _ _ _ (L.site _ _ _ _),map_add,L.twins.rows_scale]
  rfl

theorem moved_recipe (hr : s+m < r) {l : List ℕ} {j : ℕ} (hl : l.length < j)
    (hj : j < m) (b) : L.Recipe s r (L.moved r b l j) 0 := by
  apply L.power_recipe (by omega)
  change -(r:ℤ) ≤ _ ∧ _ ≤ (r:ℤ) ∧ _
  have := inside (d := r+1) hl hj (by omega)
  dsimp only at this
  omega

theorem remaining_recipe (hs : L.Supported X m s) (hr : s+m < r)
    (b) (l : List ℕ) (j k : ℕ) (hl : l.length < j) (hu : l.Sublist (List.range j))
    (hk : j+k ≤ m) (t : Fin (n*2)) :
    L.Recipe s r (fun q => L.remaining X r b l j k q t)
      (L.twins.rows b (X b) (L.twins.subword l) t) := by
  induction k generalizing j l with
  | zero =>
    simp only [remaining,List.range'_zero,factorsAt,Twins.factors,List.map_nil,List.prod_nil,mul_one]
    exact Recipe.const (by omega) (hs _ _ _ (hu.trans (List.range_sublist.mpr (by omega))))
  | succ k ih =>
    have h₀ := ih l (j+1) (by omega) (hu.trans (List.range_sublist.mpr (by omega))) (by omega)
    have h₁ := ih (l++[j]) (j+1) (by simp; omega)
      (by rw [List.range_succ]; exact hu.append_right _) (by omega)
    have he := h₀.add ((L.moved_recipe hr hl (by omega) b).mul h₁)
    simpa only [zero_mul,add_zero,remaining_succ] using he

/-- The suffix after the first skipped factor. The full prefix,
including the case m = 0, contributes a suffix of length zero. -/
def coefficient (r m : ℕ) (b : Bool) (i q : ℕ) (t : Fin (n*2)) :=
  L.remaining X r b (List.range i) (i+1) (m-(i+1)) q t

theorem coefficient_recipe (hs : L.Supported X m s) (hr : s+m < r) (b) (i : ℕ)
    (hi : i ≤ m) (t : Fin (n*2)) :
    L.Recipe s r (fun q => L.coefficient X r m b i q t)
      (L.twins.rows b (X b) (L.twins.omegaWord i) t) := by
  by_cases he : i = m
  · subst i
    simp only [coefficient,remaining,show m-(m+1)=0 by omega,List.range'_zero,
      factorsAt,Twins.factors,List.map_nil,List.prod_nil,mul_one,Twins.subword_range]
    refine Recipe.const (by omega) ?_
    rw [← Twins.subword_range]
    exact hs _ _ _ (List.Sublist.refl _)
  rw [← Twins.subword_range]
  exact L.remaining_recipe X hs hr _ _ _ _ (by simp) (List.range_sublist.mpr (by omega)) (by omega) _

end Limits
end
end FreeCenter
