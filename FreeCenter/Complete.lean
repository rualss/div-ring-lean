module

public import FreeCenter.Joint

/-! Simultaneous construction and precise scope of the introduction,
`aux:coherence`. The construction depends only on k, C and the set
to encode in §7. Later test objects may be arbitrarily large. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} {C : Type w} [Field k] [DivisionRing C] [Algebra k C]

namespace Graph

open WP
open scoped Computability

variable {S : Set ℕ} {M : Model.{u,v,w} k C}

/-- All model-dependent numbered theorems with one common choice of
the data, including the graph and the additional §9 requirements. -/
structure Joint (d : Data S M) : Prop where
  scheduled : M.Scheduled
  fields : M.FieldConclusions
  order : Model.OrderConclusions.{u,v,w,z} M
  recovery : ∀ L : Type z, ∀ [DivisionRing L], M.Reconstruction L
  countable : Countable Vertex
  extension : ∀ A : Set Side, A.Finite → ∀ B ⊆ A,
    ∃ j, ∀ i ∈ A, (edge S i j ↔ i ∈ B) ∧ (edge S j i ↔ i ∈ B)
  universal : ∀ {A B : Type z} [Countable A] [Countable B] (R : A → B → Prop),
    ∃ (f : A ↪ Side) (g : B ↪ Side), ∀ i j, edge S (f i) (g j) ↔ R i j
  conjugates : ∀ x, ∃ n : M.N, MulAut.conj n M.Y = d.vertex x
  embedded : Function.Injective d.vertex ∧
    ∀ x y, PositivePair (d.vertex x) (d.vertex y) ↔ Adj S x y
  quotients : ∀ j : M.ι, ∃ s : Search, AllQuotients d j s
  presentations : ¬REPred (· ∈ S) → Consequences.{u,v,w,z} M
  independence : ∀ {G : Type z} [Group G] [Nontrivial G] (f : M.N →* G),
    Function.Surjective f → ∃ a : ℕ ↪ G, ∀ U : Set ℕ, U.Finite → ∀ V ⊆ U, ∃ b : G,
      ∀ i ∈ U, realizes (a i) b ↔ i ∈ V

/-- Each construction equipped with both sets of extra data works.
In particular, the witness is independent of the universe z of test
groups, rings, graphs and modules. -/
theorem Data.joint (d : Data S M) (h : M.Scheduled) : Joint.{u,v,w,z} d := by
  obtain ⟨hc,hq,hp⟩ := d.result.{_,_,_,z}
  refine ⟨h,M.field_conclusions,M.order_conclusions h,M.reconstruction,inferInstance,?_,
    fun R => universal S R,hc,d.original,hq,hp,fun f => d.independence f⟩
  intro A hA B hB
  obtain ⟨j,_,hj⟩ := extension S A hA B hB 0
  exact ⟨j,hj⟩

end Graph

variable (k C)

/-- Theorems 1–8, A and B on one model. The extra assumption on C
appears only in the conjugacy clause. The §7 coding set is arbitrary,
and its nonenumerability is used only for the presentation conclusions. -/
theorem complete [Countable C] (S : Set ℕ) :
    ∃ (M : Model.{max v w,v,w,0} k C) (d : Graph.Data S M), Graph.Joint.{max v w,v,w,z} d := by
  obtain ⟨M,hM,⟨d⟩⟩ := Graph.build S k C
  exact ⟨M,d,d.joint hM⟩

/-- `cor:continuum` with the same conclusions on each example,
including undecidability for the displayed two-generator simple group.
The excluded ring isomorphisms are abstract unital ring isomorphisms. -/
theorem complete_family [Countable C] :
    ∃ (b : Set ℕ → Graph.Index) (E : (s : Set ℕ) → Graph.Example.{max v w} k C (b s)),
      (∀ s, (E s).Spec.{_,z} ∧ Graph.Joint.{max v w,v,w,z} (E s).d) ∧
      ∀ s t, s ≠ t → IsEmpty ((E s).H ≃* (E t).H) ∧
        IsEmpty ((E s).D ≃+* (E t).D) := by
  obtain ⟨b,E,h,he⟩ := Graph.continuum.{v,w,z} k C
  exact ⟨b,E,fun s => ⟨h s,(E s).d.joint (E s).scheduled⟩,he⟩

end
end FreeCenter
