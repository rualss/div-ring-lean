module

public import FreeCenter.Graph.Result

/-! The induced embedding statement in `thm:graph`(a) directly as a
group-valued construction. Both vertex families are chosen before
the quotient. For the asymmetric word, order its arguments by the
two parts as at lines 1209–1215. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Graph


variable {A B : Type*}

def adjacent (R : A → B → Prop) : A ⊕ B → A ⊕ B → Prop
  | .inl a, .inr b => R a b
  | .inr b, .inl a => R a b
  | _, _ => False

namespace Data

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] {S : Set ℕ}
    {M : Model.{u} k C} (d : Data S M)

/-- Every adjacent pair admits a labeling of its two members that
satisfies the word, in every homomorphic image. -/
theorem unordered_word {H : Type*} [Group H] (f : M.N →* H) {x y : Vertex} (h : Adj S x y) :
    ∃ a b : H, ({a,b} : Set H) = {f (d.vertex x), f (d.vertex y)} ∧ WordRelation a b := by
  rcases x with i|i <;> rcases y with j|j
  · exact h.elim
  · exact ⟨_,_,rfl,(d.edge_result h).2.map f⟩
  · exact ⟨_,_,Set.pair_comm _ _,(d.edge_result (i := j) (j := i) h).2.map f⟩
  · exact h.elim

include d in
theorem induced [Countable A] [Countable B] (R : A → B → Prop) :
    ∃ v : A ⊕ B ↪ M.N, (∀ x, ∃ n : M.N, MulAut.conj n M.Y = v x) ∧
      ∀ {H : Type w} [Group H] [Nontrivial H] (q : M.N →* H), Function.Surjective q →
        Function.Injective (q ∘ v) ∧
        (∀ x y, (PositivePair (q (v x)) (q (v y)) ↔ adjacent R x y) ∧
          (Subgroup.closure ({q (v x),q (v y)} : Set H) = ⊤ ↔ adjacent R x y) ∧
          (Subgroup.centralizer ({q (v x),q (v y)} : Set H) = Subgroup.center H ↔ adjacent R x y)) ∧
        ∀ a b, R a b → WordRelation (q (v (.inl a))) (q (v (.inr b))) := by
  obtain ⟨l,r,he⟩ := universal S R
  let e : A ⊕ B ↪ Vertex := Function.Embedding.sumMap l r
  have ha (x y) : Adj S (e x) (e y) ↔ adjacent R x y := by
    rcases x with i|i <;> rcases y with j|j
    · exact Iff.rfl
    · exact he _ _
    · exact he _ _
    · exact Iff.rfl
  refine ⟨e.trans ⟨d.vertex,d.original.1⟩,fun x => d.all_conjugate (e x),?_⟩
  intro H _ _ q hq
  refine ⟨(d.quotient_injective q hq).comp e.injective,?_,?_⟩
  · intro x y
    exact ⟨(d.positive_iff q hq _ _).trans (ha x y),(d.group_iff q hq _ _).trans (ha x y),
      (d.centralizer_iff q hq _ _).trans (ha x y)⟩
  intro a b h
  exact (d.edge_result ((he a b).mpr h)).2.map q

end Data
end Graph
end
end FreeCenter
