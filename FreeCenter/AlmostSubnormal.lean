module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.OrderOfElement

/-! Almost subnormality (§1) and the finite-index step of `lem:subnormal` (§10). -/

@[expose] public section

namespace FreeCenter

universe u

variable {G : Type u} [Group G]

/-- A finite chain up to the ambient group. Each inclusion is normal or of
finite index *in the next subgroup*. -/
inductive AlmostSubnormal : Subgroup G → Prop where
  | top : AlmostSubnormal (⊤ : Subgroup G)
  | step {H K : Subgroup G} (le : H ≤ K) (chain : AlmostSubnormal K)
      (link : (H.subgroupOf K).Normal ∨ (H.subgroupOf K).FiniteIndex) :
      AlmostSubnormal H

/-- The hypothesis needed to eliminate the finite-index steps of the chain.
The target universe suffices for quotients of subgroups of the ambient group. -/
def NoFiniteQuotients (H : Type u) [Group H] : Prop :=
  ∀ (F : Type u) [Group F] [Finite F] (f : H →* F) (x : H), f x = 1

/-- Refine the chain from the top down, keeping `H` inside the new subgroup.
At a finite-index step, the quotient by the normal core is finite. -/
private theorem refine_chain {H K : Subgroup G} (h : NoFiniteQuotients H)
    (chain : AlmostSubnormal K) (hHK : H ≤ K) :
    ∃ T : Subgroup G, H ≤ T ∧ T ≤ K ∧ T.IsSubnormal := by
  induction chain with
  | top => exact ⟨⊤, le_top, le_rfl, .top⟩
  | @step K P hKP _ link ih =>
    obtain ⟨T, hHT, hTP, hT⟩ := ih (hHK.trans hKP)
    let C := (K.subgroupOf P).normalCore
    let S := C.comap (Subgroup.inclusion hTP)
    have hS : S.Normal := inferInstance
    refine ⟨S.map T.subtype, ?_, ?_, hS.isSubnormal.trans' hT⟩
    · intro x hx
      refine ⟨⟨x, hHT hx⟩, ?_, rfl⟩
      change (⟨x, hTP (hHT hx)⟩ : P) ∈ (K.subgroupOf P).normalCore
      rcases link with hn | hf
      · rw [Subgroup.normalCore_eq_self]
        exact hHK hx
      · apply (QuotientGroup.eq_one_iff _).mp
        exact h _ ((QuotientGroup.mk' C).comp (Subgroup.inclusion (hHT.trans hTP))) ⟨x, hx⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (K.subgroupOf P).normalCore_le (x := Subgroup.inclusion hTP x) hx

/-- The group argument in `lem:subnormal`. In the paper one must still
establish the hypothesis on finite quotients for the image of Φ. -/
theorem AlmostSubnormal.isSubnormal {H : Subgroup G}
    (chain : AlmostSubnormal H) (h : NoFiniteQuotients H) : H.IsSubnormal := by
  obtain ⟨T, hHT, hTH, hT⟩ := refine_chain h chain le_rfl
  rwa [le_antisymm hHT hTH]

/-- The generation property used in §10. Each generator has roots of every
positive order in the group. -/
def GeneratedByDivisibleElements (N : Type*) [Group N] : Prop :=
  Subgroup.closure {x : N | ∀ n : ℕ, 0 < n → ∃ y : N, y ^ n = x} = ⊤

variable {N : Type*} [Group N]

/-- In any finite image, each such generator is a power with exponent the
order of the target, so the entire image is trivial. -/
theorem GeneratedByDivisibleElements.map_eq_one (h : GeneratedByDivisibleElements N)
    {F : Type*} [Group F] [Finite F] (f : N →* F) (x : N) : f x = 1 := by
  have hker : ⊤ ≤ f.ker := by
    rw [← show Subgroup.closure _ = ⊤ from h, Subgroup.closure_le]
    intro a ha
    obtain ⟨b, rfl⟩ := ha (Nat.card F) Nat.card_pos
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, pow_card_eq_one']
  exact hker (Subgroup.mem_top x)

/-- Both conclusions of the group argument in `lem:subnormal`, for an
arbitrary homomorphism Φ and a map π into its target. -/
theorem GeneratedByDivisibleElements.subnormal_range_and_comap (h : GeneratedByDivisibleElements N)
    (Φ : N →* G) (chain : AlmostSubnormal Φ.range)
    {L : Type*} [Group L] (π : L →* G) :
    Φ.range.IsSubnormal ∧ (Φ.range.comap π).IsSubnormal := by
  have hs : Φ.range.IsSubnormal := by
    apply chain.isSubnormal
    intro F _ _ f x
    obtain ⟨y, rfl⟩ := Φ.rangeRestrict_surjective x
    exact h.map_eq_one (f.comp Φ.rangeRestrict) y
  exact ⟨hs, hs.comap π⟩

end FreeCenter
