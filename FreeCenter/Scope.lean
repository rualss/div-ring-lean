module

public import FreeCenter.Complete

/-! Exact range of the introduction (`aux:abstract`, `aux:coherence`).
Theorems 1 and 2 give the forward construction for countable inputs.
Nonempty binary words prove the converse in every universe. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} {C : Type w} [Field k] [DivisionRing C] [Algebra k C]

/-- The ring and reconstruction assertions from lines 73–78.
The two positive generators of the commutator are conjugate
inside that commutator and satisfy the stated word. -/
structure Introduction (k : Type v) (D : Type u) [Field k] [DivisionRing D]
    [Algebra k D] : Prop where
  center : ringCenter D = (algebraMap k D).fieldRange
  dimension : Module.rank k D = Cardinal.aleph0
  units : ∃ a b : Dˣ, PositivePair a b
  derived : ∃ y z : commutator Dˣ, PositivePair y z ∧
    (∃ h : commutator Dˣ, MulAut.conj h y = z) ∧ WordRelation y z
  reconstruct : ∀ (L : Type z) [DivisionRing L] (Φ : projectiveCommutator D →* ProjectiveUnits L),
    Function.Injective Φ → AlmostSubnormal Φ.range →
    (∃! ψ : Orientation D L, ∀ x : commutator Dˣ,
      Φ (derivedProject D x) = project L (Orientation.theta ψ x.val)) ∧
    Φ.range = projectiveCommutator L

theorem Model.introduction (M : Model.{u,v,w} k C) : Introduction.{u,v,z} k M.D := by
  obtain ⟨a,b,hab,_⟩ := M.generation.1 _ M.L.c_trans
  let j := Classical.arbitrary M.ι
  exact ⟨M.main.central,M.main.rank,⟨a,b,hab⟩,
    ⟨M.Y,M.Z j,M.pair j,M.internal j,M.pair_word j⟩,fun _ _ => M.theorem_A⟩

theorem Introduction.countable {D : Type u} [DivisionRing D] [Algebra k D]
    (h : Introduction.{u,v,z} k D) : Countable k := by
  obtain ⟨a,b,hab⟩ := h.units
  have : Countable D := countable_of_positive_units hab
  exact (algebraMap k D).injective.countable

/-- Countability of k is both necessary and sufficient for the
joint assertions about D in the abstract. -/
theorem introduction_iff (k : Type v) [Field k] :
    (∃ (D : Type v) (_ : DivisionRing D) (_ : Algebra k D),
      Introduction.{v,v,z} k D) ↔ Countable k := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact h.countable
  · intro h
    obtain ⟨M,_,_⟩ := complete.{v,v,z} k k ∅
    exact ⟨M.D,inferInstance,inferInstance,M.introduction⟩

/-- With C specified as in Theorem 1 the same sharp condition
is countability of C. S is still an arbitrary subset of ℕ. -/
theorem complete_iff (k : Type v) (C : Type w) [Field k] [DivisionRing C]
    [Algebra k C] (S : Set ℕ) :
    (∃ (M : Model.{max v w,v,w,0} k C) (d : Graph.Data S M), Graph.Joint.{max v w,v,w,z} d)
      ↔ Countable C := by
  constructor
  · rintro ⟨M,_,h⟩
    have := h.fields.countable
    exact h.fields.main.base.countable
  exact fun _ => complete k C S

end
end FreeCenter
