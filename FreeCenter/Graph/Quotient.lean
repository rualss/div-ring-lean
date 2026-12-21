module

public import FreeCenter.Graph.Vertices

/-! The quotient-invariant graph tests in `thm:graph`(a). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Graph


namespace Data

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] {S : Set ℕ}
    {M : Model.{u} k C} (d : Data S M)

variable {H : Type*} [Group H] [Nontrivial H] (f : M.N →* H) (hf : Function.Surjective f)

omit [Nontrivial H] in
include hf in
theorem quotient_pair {x y : Vertex} (h : Adj S x y) :
    PositivePair (f (d.vertex x)) (f (d.vertex y)) := by
  rcases x with x | x <;> rcases y with y | y
  · exact h.elim
  · exact (d.edge_result h).1.image f hf
  · exact (d.edge_result (i := y) (j := x) h).1.symm.image f hf
  · exact h.elim

include hf in
theorem obstruction {x y : Vertex} (h : ¬Adj S x y) :
    ∃ a : H, Commute a (f (d.vertex x)) ∧ Commute a (f (d.vertex y)) ∧
      a ∉ Subgroup.center H := by
  obtain ⟨a,ha,hx,hy⟩ := d.nonedge_witness h
  have := M.perfect
  exact ⟨_,hx.map f,hy.map f,ha.noncentral f hf⟩

include hf in
theorem centralizer_iff (x y : Vertex) :
    Subgroup.centralizer ({f (d.vertex x),f (d.vertex y)} : Set H) = Subgroup.center H ↔
      Adj S x y := by
  constructor
  · intro he
    by_contra hn
    obtain ⟨a,hx,hy,ha⟩ := d.obstruction f hf hn
    apply ha
    rw [← he,Subgroup.mem_centralizer_iff]
    rintro b (rfl | h)
    · exact hx.symm.eq
    obtain rfl := Set.mem_singleton_iff.mp h
    exact hy.symm.eq
  · exact fun h => Generates.centralizer (d.quotient_pair f hf h).spans

include hf in
theorem group_iff (x y : Vertex) :
    Subgroup.closure ({f (d.vertex x),f (d.vertex y)} : Set H) = ⊤ ↔ Adj S x y :=
  ⟨fun h => (d.centralizer_iff f hf _ _).mp (Generates.centralizer h),
   fun h => (d.quotient_pair f hf h).spans⟩

include hf in
theorem positive_iff (x y : Vertex) :
    PositivePair (f (d.vertex x)) (f (d.vertex y)) ↔ Adj S x y :=
  ⟨fun h => (d.group_iff f hf _ _).mp h.spans,d.quotient_pair f hf⟩

include hf in
theorem quotient_injective : Function.Injective (f ∘ d.vertex) := by
  intro x y he
  by_contra hn
  obtain ⟨z,hx,hy⟩ := separated S hn
  apply hy
  rw [← d.positive_iff f hf,← show f (d.vertex x) = f (d.vertex y) from he]
  exact d.quotient_pair f hf hx

/-- All tests are unordered. For the word YZ⁸… the first and second
parts supply Y and Z respectively, as in lines 1209–1215. -/
theorem tests (K : Subgroup M.N) [K.Normal] (hk : K ≠ ⊤) :
    let q := QuotientGroup.mk' K
    let a := q ∘ d.vertex
    Function.Injective a ∧
    (∀ x y, (PositivePair (a x) (a y) ↔ Adj S x y) ∧
      (Subgroup.closure ({a x,a y} : Set (M.N ⧸ K)) = ⊤ ↔ Adj S x y) ∧
      (Subgroup.centralizer ({a x,a y} : Set (M.N ⧸ K)) = Subgroup.center (M.N ⧸ K) ↔
        Adj S x y)) ∧
    ∀ i j, edge S i j → WordRelation (a (.inl i)) (a (.inr j)) := by
  have : Nontrivial (M.N ⧸ K) := QuotientGroup.nontrivial_iff.mpr hk
  let q := QuotientGroup.mk' K
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective K
  exact ⟨d.quotient_injective q hq,fun x y =>
    ⟨d.positive_iff _ hq x y,d.group_iff _ hq x y,d.centralizer_iff _ hq x y⟩,
    fun _ _ he => (d.edge_result he).2.map q⟩

include d hf in
/-- Every nontrivial homomorphic image has infinitely many distinct
vertices, even before passing to a simple quotient. -/
theorem quotient_infinite : Infinite H :=
  Infinite.of_injective (fun n : ℤ => f (d.first (seq n)))
    (fun _ _ h => Sum.inl.inj (Sum.inl.inj (d.quotient_injective f hf
      (a₁ := .inl (.inl _)) (a₂ := .inl (.inl _)) h)))

end Data
end Graph
end
end FreeCenter
