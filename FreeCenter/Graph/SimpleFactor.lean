module

public import FreeCenter.Graph.Result
public import Mathlib.GroupTheory.Subgroup.Simple

/-! Maximal proper normal subgroups for `cor:continuum`.
Here the normal generator Y suffices for the chain argument. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Graph


variable {G : Type*} [Group G] [Nontrivial G]

theorem simple_quotient {x : G} (h : NormalGenerator x) :
    ∃ (K : Subgroup G) (_ : K.Normal), K ≠ ⊤ ∧ IsSimpleGroup (G ⧸ K) := by
  let s := {H : Subgroup G | H.Normal ∧ H ≠ ⊤}
  have hb : (⊥ : Subgroup G) ∈ s := ⟨inferInstance,bot_ne_top⟩
  have hc : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ u ∈ s, ∀ z ∈ c, z ≤ u := by
    intro c hs hchain y hy
    have hm := @Subgroup.mem_sSup_of_directedOn G _ c ⟨y,hy⟩ hchain.directedOn
    refine ⟨sSup c,⟨⟨?_⟩,?_⟩,fun _ => le_sSup⟩
    · intro a ha b
      obtain ⟨H,hH,ha⟩ := hm.mp ha
      exact hm.mpr ⟨H,hH,(hs hH).1.conj_mem _ ha b⟩
    · intro he
      obtain ⟨H,hH,hx⟩ := hm.mp (show x ∈ sSup c from he.symm ▸ Subgroup.mem_top _)
      exact (hs hH).2 (h H (hs hH).1 hx)
  obtain ⟨K,_,hk⟩ := zorn_le_nonempty₀ s hc ⊥ hb
  have : K.Normal := hk.prop.1
  have hK := hk.prop.2
  have : Nontrivial (G ⧸ K) := QuotientGroup.nontrivial_iff.mpr hK
  refine ⟨K,inferInstance,hK,⟨?_⟩⟩
  intro L hn
  let f := QuotientGroup.mk' K
  have hi := Subgroup.comap_injective (QuotientGroup.mk'_surjective K)
  by_cases hL : L.comap f = ⊤
  · exact Or.inr (hi (hL.trans (Subgroup.comap_top f).symm))
  left
  apply hi
  change L.comap f = f.ker
  have he : f.ker = K := QuotientGroup.ker_mk' _
  rw [he]
  refine (hk.eq_of_le ⟨hn.comap _,hL⟩ ?_).symm
  exact le_trans he.ge (Subgroup.comap_mono (f := f) bot_le)

end Graph
end
end FreeCenter
