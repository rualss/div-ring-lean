module

public import FreeCenter.Trans.Base

/-! The induction invariant in `con:segments` and `aux:schedule`.
Two successive intervals suffice to build the next one. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open FreeCenter.Trans

variable {k : Type v} [Field k] {ι : Type w}

/-- Data kept as the interval length increases. The labels of the
ordinary reserve are the given words. The additional reserve is
indexed by its later stage of use. -/
structure Stage (S : Start.{u,v,w} k ι) (z : Label → S.P.Eˣ) (n : ℕ) where
  M : Piece.{u} k
  P : Piece.{u} k
  [cm : Countable M.E]
  [cp : Countable P.E]
  A : Window S.P M n
  L : Window S.P P (n+1)
  e : M.Edge P
  he : A.Faces L e
  gen : e.Generates
  x : ι → S.P.Eˣ
  hx : ∀ j, x j ∈ S.words j
  tail : Tail (X := S.P) (M := M) z n L e.right x
  back : Back (X := S.P) (M := M) z n L e.left

attribute [instance] Stage.cm Stage.cp

namespace Stage

variable {S : Start.{u,v,w} k ι} {z : Label → S.P.Eˣ} {n : ℕ} (a : Stage S z n)

theorem trans : Transcendental k (a.P.c : a.P.E) := by
  rw [← a.L.square 0,umap_val]
  exact (transcendental_map_iff _).mpr (S.F.edge.trans S.trans)

theorem spare : FreeLetters a.e.right (fun p => a.L.pt 0 (pair (X := S.P) z n p)) :=
  FreeLetters.swap a.tail |>.left_of_sum

/-- All conclusions of a step, preserving the actual maps in the
reflection and all scheduled families. -/
structure Successor where
  Q : Piece.{u} k
  f : a.P.Edge Q
  g : a.M.Arrow Q
  Z : Window S.P Q (n+2)
  faces : a.L.Faces Z f
  compat : a.e.Compatible f g
  gen : f.Generates
  realizes : g.Realizes
  solves : Piece.Solves Z g S.words
  done : Done z a.A a.L a.e f g
  tail : Tail (X := S.P) (M := a.P) z (n+1) Z f.right (Allocation.next a.x S.P.c)
  back : Back (X := S.P) (M := a.P) z (n+1) Z f.left
  words : ∀ j, Allocation.next a.x S.P.c j ∈ S.words j

def Successor.stage {a : Stage S z n} (b : a.Successor) : Stage S z (n+1) where
  M := a.P
  P := b.Q
  cm := a.cp
  cp := b.gen.countable
  A := a.L
  L := b.Z
  e := b.f
  he := b.faces
  gen := b.gen
  x := Allocation.next a.x S.P.c
  hx := b.words
  tail := b.tail
  back := b.back

section Iterate

variable {T : Start.{max u v w,v,w} k ι} {y : Label → T.P.Eˣ} [Nonempty ι]

theorem next_exists (b : Stage T y n) : Nonempty b.Successor := by
  obtain ⟨R,hr⟩ := Piece.realize b.M
  obtain ⟨Q,f,g,Z,hZ,hg,hf,hs,hd,ht,hb,hw⟩ :=
    Trans.step.{u,v,w} b.he R.i b.trans b.tail T.c_word b.hx
  exact ⟨⟨Q,f,g.comp R.i,Z,hZ,hg,hf,hr.up g,hs,hd,ht,hb,hw⟩⟩

def advance (b : Stage T y n) : b.Successor :=
  Classical.choice (next_exists.{u,v,w} b)

/-- Primitive recursion starts immediately after the two special rows.
The middle of the successor is definitionally the previous left window. -/
def run (b : Stage T y 1) : ∀ n : ℕ, Stage T y (n+1)
  | 0 => b
  | m+1 => (advance.{u,v,w} (run b m)).stage

end Iterate
end Stage
end
end FreeCenter
