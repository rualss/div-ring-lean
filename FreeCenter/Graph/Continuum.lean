module

public import FreeCenter.Graph.Factors

/-! Continuum many pairwise nonisomorphic groups and division rings,
`cor:continuum`, with the nonenumerability and undecidability in
the introduction. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

namespace Graph


open WP

variable (k : Type v) (C : Type w) [Field k] [DivisionRing C] [Algebra k C] [Countable C]

theorem example_exists (i : Index) : Nonempty (Example.{max v w} k C i) := by
  obtain ⟨M,hM,⟨d⟩⟩ := build i.val k C
  have := M.nontrivial_N
  obtain ⟨K,hK,hp,hs⟩ := simple_quotient M.normally_Y
  exact ⟨⟨M,hM,d,K,hp,hs⟩⟩

/-- All the stated properties of one example. -/
def Example.Spec {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] {i : Index}
    (a : Example.{u} k C i) : Prop :=
  (Infinite a.H ∧ Countable a.H ∧ IsSimpleGroup a.H ∧
    ∃ x y : a.H, PositivePair x y ∧ Subgroup.closure ({x,y} : Set a.H) = ⊤ ∧
      ¬ComputablePred (· ∈ problem x y)) ∧
  (Countable a.D ∧ ringCenter a.D = (algebraMap k a.D).fieldRange) ∧
  ¬Relators.GroupRE.{u,z} a.H ∧ ¬RingTerms.RingRE.{u,z} a.D

theorem Example.spec {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] {i : Index}
    (a : Example.{u} k C i) : a.Spec.{_,z} := by
  let t := Classical.arbitrary a.model.ι
  have h := a.generates t
  exact ⟨⟨a.infinite,inferInstance,a.simple,_,_,h,h.spans,fun he =>
    a.d.not_problem i.prop a.q a.onto (a.model.pair t) he.to_re⟩,
    ⟨inferInstance,a.model.main.central⟩,a.d.not_group i.prop a.q a.onto,a.d.not_ring i.prop⟩

/-- The two families can be thinned simultaneously. Each simple group
is the simple quotient of N in the corresponding model, and the ring
isomorphisms excluded here need not preserve k. -/
theorem continuum :
    ∃ (b : Set ℕ → Index) (E : (s : Set ℕ) → Example.{max v w} k C (b s)),
      (∀ s, (E s).Spec.{_,z}) ∧
      ∀ s t, s ≠ t → IsEmpty ((E s).H ≃* (E t).H) ∧ IsEmpty ((E s).D ≃+* (E t).D) := by
  let F (i : Index) := Classical.choice (example_exists k C i)
  obtain ⟨b,hb⟩ := Example.distinguishing F
  exact ⟨b,fun s => F (b s),fun _ => Example.spec _,hb⟩

/-- Specializing C to k imposes only the countability restriction of
Theorem 1 on the prescribed center. -/
theorem continuum_center [Countable k] :
    ∃ (b : Set ℕ → Index) (E : (s : Set ℕ) → Example.{v} k k (b s)),
      (∀ s, (E s).Spec.{_,z}) ∧
      ∀ s t, s ≠ t → IsEmpty ((E s).H ≃* (E t).H) ∧ IsEmpty ((E s).D ≃+* (E t).D) :=
  continuum k k

end Graph
end
end FreeCenter
