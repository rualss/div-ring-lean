module

public import FreeCenter.Stuth.Invariant

/-! The subnormal normalizer theorem of Stuth, `base:stuth`,
for arbitrary division rings. The induction handles all chains
at once and does not assume an infinite center. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Stuth

variable {D : Type*} [DivisionRing D] {K : Subfield D} {H : Subgroup Dˣ}
    {x y z g : Dˣ}


variable {n : ℕ}

theorem dichotomy_of_generation (hs : GeneratesAt D n) (hl : Level n H)
    (hn : ¬ H ≤ Subgroup.center Dˣ) (h : Normalizes H K) :
    K ≤ ringCenter D ∨ K = ⊤ := by
  have he := hs H hl hn
  by_cases hh : H ≤ unitsOf K
  · exact Or.inr (top_unique (he ▸ generatedUnits_le.mpr hh))
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hh
  have hc : x ∈ unitsOf (centralizer (K : Set D)) := outside_commutes hs hl (norm_iff.mpr h) hx hx'
  left
  intro t ht
  apply central_of_generates he
  intro y hy
  have hy' : y ∈ unitsOf (centralizer K) := by
    by_cases hz : y ∈ unitsOf K
    · have hxy : x*y ∉ unitsOf K := fun hh => hx' (((unitsOf K).mul_mem_cancel_right hz).mp hh)
      exact ((unitsOf (centralizer (K : Set D))).mul_mem_cancel_left (y := y) hc).mp
        (outside_commutes hs hl (norm_iff.mpr h) (mul_mem hx hy) hxy)
    exact outside_commutes hs hl (norm_iff.mpr h) hy hz
  exact (mem_centralizer.mp hy' _ ht).symm

theorem generation (D : Type*) [DivisionRing D] (n : ℕ) : GeneratesAt D n := by
  induction n with
  | zero =>
    intro H h hn
    rw [Level] at h
    subst H
    exact generatedUnits_eq_top_of_normal hn
  | succ n ih =>
    intro H hh hn
    obtain ⟨M,hl,hN,hm⟩ := hh
    apply (dichotomy_of_generation ih hm (fun h => hn (hl.trans h))
      (normalizes_generatedUnits hl hN)).resolve_left
    rwa [generatedUnits_le,unitsOf_ringCenter]

end Stuth

variable {D : Type*} [DivisionRing D] {H : Subgroup Dˣ} {K : Subfield D}

theorem stuth (hs : H.IsSubnormal) (hn : ¬ H ≤ Subgroup.center Dˣ) (h : Normalizes H K) :
    K ≤ ringCenter D ∨ K = ⊤ := by
  obtain ⟨n,hl⟩ := Stuth.depth hs
  exact Stuth.dichotomy_of_generation (Stuth.generation _ n) hl hn h

theorem generatedUnits_eq_top (hs : H.IsSubnormal) (hn : ¬ H ≤ Subgroup.center Dˣ) :
    generatedUnits H = ⊤ := by
  obtain ⟨n,hl⟩ := Stuth.depth hs
  exact Stuth.generation _ n H hl hn

theorem centralizer_subnormal (hs : H.IsSubnormal) (hn : ¬ H ≤ Subgroup.center Dˣ) :
    Subgroup.centralizer (H : Set Dˣ) = Subgroup.center Dˣ := by
  apply le_antisymm _ (Subgroup.center_le_centralizer _)
  intro x hx
  rw [← unitsOf_ringCenter]
  exact Stuth.central_of_generates (generatedUnits_eq_top hs hn)
    (fun g hg => congrArg Units.val (Subgroup.mem_centralizer_iff.mp hx g hg))

end
end FreeCenter
