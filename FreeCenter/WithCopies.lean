module

public import FreeCenter.Scope
public import FreeCenter.Central.Copies

/-! A choice attaining the extra hypothesis of `thm:conj` at the
same time as the graph and transitivity requests of `aux:coherence`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} {C : Type w} [Field k] [DivisionRing C] [Algebra k C]

variable {B : Type*} [DivisionRing B] [Algebra k B]

/-- View the same construction over a smaller prescribed input. -/
def Model.restrictInput (M : Model.{u,v,_,_} k B) (i : C →ₐ[k] B) : Model.{u} k C :=
  ⟨M.ι,M.S,M.I,M.L,M.root,M.c.comp i,fun x => M.fixed (i x)⟩

def Graph.Data.restrictInput {S : Set ℕ} {M : Model.{u} k B}
    (d : Graph.Data S M) (i : C →ₐ[k] B) : Graph.Data S (M.restrictInput i) :=
  ⟨d.p,d.q,d.fixedP,d.fixedQ,d.edgeWord,d.nonedge,d.motion⟩

/-- All the specified k-isomorphisms are implemented by N. -/
def Model.FiniteConjugacy (M : Model.{u} k C) : Prop :=
  ∀ (P Q : Subfield M.D) [Algebra k P] [Algebra k Q]
    [Module.Finite k P] [Module.Finite k Q],
    (∀ a : k, (algebraMap k P a : M.D) = algebraMap k M.D a) →
    (∀ a : k, (algebraMap k Q a : M.D) = algebraMap k M.D a) →
    ∀ e : P ≃ₐ[k] Q, ∃ d ∈ M.N, ∀ x : P, ad d x = e x

/-- This is an existence strengthening. The parameter C of the
construction can be enlarged to an EC one before starting the
interval induction. For an already chosen model the statement
with the manuscript's precise assumption remains `Model.conjugacy`. -/
theorem complete_with_copies (k : Type v) (C : Type w) [Field k] [DivisionRing C]
    [Algebra k C] [Countable C] (S : Set ℕ) :
    ∃ (M : Model.{max v w,v,w,0} k C) (d : Graph.Data S M),
      Graph.Joint.{max v w,v,w,z} d ∧ M.FiniteConjugacy := by
  obtain ⟨B,_,_,i,_,_,_,hc⟩ := copy_extension.{v,w,max v w} k C
  obtain ⟨M,hM,⟨d⟩⟩ := Graph.build S k B
  exact ⟨M.restrictInput i,d.restrictInput i,(d.restrictInput i).joint hM,M.conjugacy hc⟩

end
end FreeCenter
