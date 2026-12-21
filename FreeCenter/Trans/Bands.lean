module

public import FreeCenter.Trans.Endpoints

/-! Join the reserves at every position between the support interval
and the two outer endpoints. This permits simultaneous specialization
of the correction letters in `prop:trans`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : Intervals S}

namespace Limits

variable (L : Limits I.toIntervalChain)

open FreeCenter.Trans

def fringe (s l r : ℕ) := {i : ℤ | -(l:ℤ) ≤ i ∧ i ≤ r ∧ (i < -(s:ℤ) ∨ s < i)}

def independent_band (s l r N : ℕ) := FreeLetters (L.interval (-(s:ℤ)) (2*s))
  (fun p : fringe s l r × Bundle => L.fresh N p.1 p.2)

theorem base_band (s N : ℕ) (h : 2*s ≤ N) : L.independent_band s s s N := by
  let i := -(s:ℤ)-1
  have he := L.fresh_left i h
  rw [show i+1 = -(s:ℤ) by unfold i; omega] at he
  have hi (p : fringe s s s × Bundle) : False := by
    obtain ⟨hl,hr,ho⟩ := p.1.prop
    omega
  let f : fringe s s s × Bundle → Bundle := Prod.snd
  unfold independent_band
  exact (show (fun p : fringe s s s × Bundle => L.fresh N p.1 p.2) = L.fresh N i ∘ f
    from funext (fun p => (hi p).elim)).symm ▸
      (he.reindex f (fun p _ _ => (hi p).elim))

theorem enlarge {s l r N : ℕ} (hl : s ≤ l) (hr : s ≤ r) (h : L.independent_band s l r N)
    (j : ℤ) (hf : FreeLetters (L.interval (-(l:ℤ)) (l+r)) (L.fresh N j)) :
    FreeLetters (L.interval (-(s:ℤ)) (2*s))
      (fun p : ↥(insert j (fringe s l r)) × Bundle => L.fresh N p.1 p.2) := by
  obtain ⟨f,he⟩ := factor_alg (L.interval (-(l:ℤ)) (l+r)) (L.interval (-(s:ℤ)) (2*s))
    (fun x => L.band_mono (i := -(s:ℤ)) (j := -(l:ℤ)) (n := 2*s) (m := l+r)
      (by omega) (by omega) (range_self _ x))
  apply FreeLetters.insert_block (z := L.fresh N)
  apply FreeLetters.join_range (j := f) h hf he
  intro p
  obtain ⟨ha,hb,_⟩ := p.1.prop
  exact L.band_pt ha (by omega) _

theorem right_bands (s r N : ℕ) (hr : s ≤ r) (h : s+r ≤ N) : L.independent_band s s r N := by
  induction r,hr using Nat.le_induction with
  | base => exact L.base_band _ _ (by omega)
  | succ r hr ih =>
    have he := L.fresh_right (-(s:ℤ)) (show s+r ≤ N by omega)
    rw [show -(s:ℤ)+↑(s+r+1) = ((r+1 : ℕ) : ℤ) by omega] at he
    unfold independent_band
    rw [show fringe s s (r+1) = insert (↑(r+1) : ℤ) (fringe s s r) by
      ext i; simp only [fringe,Set.mem_ofPred,Set.mem_insert_iff]; omega]
    exact L.enlarge le_rfl hr (ih (by omega)) _ he

theorem bands (s l r N : ℕ) (hl : s ≤ l) (hr : s ≤ r) (h : l+r ≤ N) :
    L.independent_band s l r N := by
  induction l,hl using Nat.le_induction with
  | base => exact L.right_bands _ _ _ hr h
  | succ l hl ih =>
    have he := L.fresh_left (-(↑(l+1) : ℤ)) (show l+r ≤ N by omega)
    rw [show -(↑(l+1) : ℤ)+1 = -(l:ℤ) by omega] at he
    unfold independent_band
    rw [show fringe s (l+1) r = insert (-(↑(l+1) : ℤ)) (fringe s l r) by
      ext i; simp only [fringe,Set.mem_ofPred,Set.mem_insert_iff]; omega]
    exact L.enlarge hl hr (ih (by omega)) _ he

theorem centered_bands {s r : ℕ} (h : s ≤ r) :
    FreeLetters (L.interval (-(s:ℤ)) (2*s))
      (fun p : fringe s r r × Bundle => L.fresh (2*r) p.1 p.2) :=
  L.bands _ _ _ _ h h (by omega)

end Limits
end
end FreeCenter
