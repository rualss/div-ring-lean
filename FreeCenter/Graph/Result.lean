module

public import FreeCenter.Graph.Consequences
public import FreeCenter.Graph.IP

/-! Theorem 5, `thm:graph`. We can choose the same model for
the preceding and following theorems. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

namespace Graph


open WP
open scoped Computability

variable {k : Type v} {C : Type w} [Field k] [DivisionRing C] [Algebra k C] {S : Set ℕ}
    {M : Model.{u} k C}

def AllQuotients (d : Data S M) (j : M.ι) (s : Search) : Prop :=
  ∀ (K : Subgroup M.N) [K.Normal], K ≠ ⊤ →
    let q := QuotientGroup.mk' K
    let a := q ∘ d.vertex
    let B := problem (q M.Y) (q (M.Z j))
    Function.Injective a ∧
    (∀ x y, (PositivePair (a x) (a y) ↔ Adj S x y) ∧
      (Subgroup.closure ({a x,a y} : Set (M.N ⧸ K)) = ⊤ ↔ Adj S x y) ∧
      (Subgroup.centralizer ({a x,a y} : Set (M.N ⧸ K)) = Subgroup.center (M.N ⧸ K) ↔
        Adj S x y)) ∧
    (∀ i l, edge S i l → WordRelation (a (.inl i)) (a (.inr l))) ∧
    s.run (bit B) = oracle S ∧ oracle S ≤ᵀ oracle B

def Consequences (M : Model.{u} k C) : Prop :=
  (∀ (K : Subgroup M.N) [K.Normal], K ≠ ⊤ → ¬ Relators.GroupRE.{u,z} (M.N ⧸ K)) ∧
  ¬ RingTerms.RingRE.{u,z} M.D ∧
  (∀ {H : Type z} [Group H] (f : M.Dˣ →* H), Function.Surjective f →
    (Relators.GroupRE.{z,z} H → IsCyclic H) ∧ (Group.IsFinitelyPresented H → IsCyclic H))

theorem Data.result (d : Data S M) :
    (∀ x, ∃ n : M.N, MulAut.conj n M.Y = d.vertex x) ∧
    (∀ j : M.ι, ∃ s : Search, AllQuotients d j s) ∧
    (¬REPred (· ∈ S) → Consequences.{u,v,w,z} M) := by
  refine ⟨d.all_conjugate,fun j => ?_,fun h => ?_⟩
  · obtain ⟨s,hs⟩ := d.uniform j
    refine ⟨s,?_⟩
    intro K _ hk
    obtain ⟨ha,hb,hc⟩ := d.tests K hk
    exact ⟨ha,hb,hc,hs K hk⟩
  · refine ⟨d.not_quotient h,d.not_ring h,?_⟩
    intro H _ f hf
    exact ⟨d.cyclic h f hf,fun _ => d.cyclic_finite h f hf⟩

theorem theorem_five (k : Type v) (C : Type w) [Field k] [DivisionRing C] [Algebra k C]
    [Countable C] (S : Set ℕ) :
    Countable Vertex ∧
    (∀ A : Set Side, A.Finite → ∀ B ⊆ A,
      ∃ j, ∀ i ∈ A, (edge S i j ↔ i ∈ B) ∧ (edge S j i ↔ i ∈ B)) ∧
    (∀ {A B : Type z} [Countable A] [Countable B] (R : A → B → Prop),
      ∃ (f : A ↪ Side) (g : B ↪ Side), ∀ i j, edge S (f i) (g j) ↔ R i j) ∧
    ∃ (M : Model.{max v w,v,w,0} k C) (d : Data S M),
      (∀ x, ∃ n : M.N, MulAut.conj n M.Y = d.vertex x) ∧
      (∀ j : M.ι, ∃ s : Search, AllQuotients d j s) ∧
      (¬REPred (· ∈ S) → Consequences.{max v w,v,w,z} M) := by
  obtain ⟨M,_,⟨d⟩⟩ := build S k C
  refine ⟨inferInstance,?_,fun R => universal S R,M,d,d.result⟩
  intro A hA B hB
  obtain ⟨j,_,hj⟩ := extension S A hA B hB 0
  exact ⟨j,hj⟩


/-- The unquotiented graph of the introduction at lines 254–257. -/
theorem Data.original (d : Data S M) :
    Function.Injective d.vertex ∧
    ∀ x y, PositivePair (d.vertex x) (d.vertex y) ↔ Adj S x y := by
  have := M.nontrivial_N
  exact ⟨d.quotient_injective (MonoidHom.id _) Function.surjective_id,
    d.positive_iff (MonoidHom.id _) Function.surjective_id⟩

end Graph
end
end FreeCenter
