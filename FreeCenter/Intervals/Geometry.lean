module

public import FreeCenter.Limit.Segments

/-! The interval geometry of `con:segments` before imposing any EC
requests. This construction needs no nonemptiness condition on the
chosen family. The scheduled version is in `Initial.original`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w}

/-- Base, graded windows, adjacent translations, common-center maps
and the entire left endpoint reserve. All indices are relative to the
left endpoint. The division ring for the empty interval is S.M.E. -/
structure Segments (S : Start.{u,v,w} k ι) where
  D : ℕ → Piece.{u} k
  [countable : ∀ n, Countable (D n).E]
  W : ∀ n, Window S.P (D n) n
  edge : ∀ n, (D n).Edge (D (n+1))
  mid : ∀ n, (D n).Arrow (D (n+2))
  faces : ∀ n, (W n).Faces (W (n+1)) (edge n)
  compat : ∀ n, (edge n).Compatible (edge (n+1)) (mid n)
  gen : ∀ n, (edge n).Generates
  point : S.P.Arrow (D 0)
  point_onto : Function.Surjective point.d
  point_eq : point.e = (W 0).pt 0
  fixed : ∀ x, (W 1).pt 0 (S.F.e x) = (W 1).pt 1 (S.F.e x)
  reserve : ∀ n, ∃ x : ι → S.P.Eˣ,
    (∀ j, x j ∈ S.words j) ∧ FreeLetters (edge n).right (fun j => (W (n+1)).pt 0 (x j))
  solves : ∀ n, Piece.Solves (W (n+2)) (mid n) S.words

/-- All the same geometry holds in the chain with requests. -/
def IntervalChain.segments {S : Start.{u,v,w} k ι} (I : IntervalChain S) : Segments S :=
  ⟨I.D,I.W,I.edge,I.mid,I.faces,I.compat,I.gen,
    I.point,I.point_onto,I.point_eq,I.fixed,I.reserve,I.solves⟩

namespace Ordinary

variable {S : Start.{u,v,w} k ι} {n : ℕ} (a : Ordinary S n)

structure Growth where
  Q : Piece.{u} k
  f : a.P.Edge Q
  g : a.M.Arrow Q
  Z : Window S.P Q (n+2)
  faces : a.L.Faces Z f
  compat : a.e.Compatible f g
  gen : f.Generates
  solves : Piece.Solves Z g S.words
  tail : FreeLetters f.right (fun j => Z.pt 0 (↑(Allocation.next a.x S.P.c j)))
  words : ∀ j, Allocation.next a.x S.P.c j ∈ S.words j

def Growth.stage {a : Ordinary S n} (b : a.Growth) : Ordinary S (n+1) :=
  let _ := b.gen.countable
  ⟨a.P,b.Q,a.L,b.Z,b.f,b.faces,b.gen,
    Allocation.next a.x S.P.c,b.words,b.tail⟩

variable {T : Start.{max u v w,v,w} k ι}

open Difference

/-- With the identity diagram on the middle the coverage requirement
already holds, even if there are no parameter words. -/
theorem grow (b : Ordinary T n) : Nonempty b.Growth := by
  let F := Piece.Arrow.id b.M
  let L := batch b.A b.L F b.x
  have hc : L.rows.Covers F := fun x => Or.inl (RingHom.mem_fieldRange.mpr ⟨x,rfl⟩)
  obtain ⟨Q,f,g,hg,hf,hs,hr⟩ :=
    Piece.Batch.realize.{u,v,w,max u v w} L b.e F b.trans b.tail hc
  let Z := b.L.grow f (b.he.agree hg)
  have hz : b.L.Faces Z f := b.L.grow_faces f _
  refine ⟨⟨Q,f,g.comp F,Z,hz,hg,hf,?_,?_,fun j => reserve_mem (b.hx j) (T.c_word j) _⟩⟩
  · intro j r
    exact ⟨_,reserve_mem (b.hx j) (T.c_word j) _,_,reserve_mem (b.hx j) (T.c_word j) _,
      of_rows b.x b.he hz hg hs j r⟩
  · simpa only [L,batch_next,umap_val,hz.left 0 (Nat.zero_le _)] using hr

def growth (b : Ordinary T n) : b.Growth := Classical.choice (grow.{u,v,w} b)

def iterate (b : Ordinary T 0) : ∀ n, Ordinary T n
  | 0 => b
  | n+1 => (growth.{u,v,w} (iterate b n)).stage

end Ordinary

/-- Unconditional `con:segments` at all lengths, for the supplied
base point. Each step uses the actual generated division ring. -/
theorem Start.segments (S : Start.{max u v w,v,w} k ι) [Countable S.P.E] :
    Nonempty (Segments S) := by
  obtain ⟨P,e,b,hb,he,_,ht⟩ := first.{u,v,w} S
  have hw (j) : S.w j ∈ S.words j := by
    exact mul_mem (mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
      (Subgroup.subset_closure (Or.inr (Set.mem_insert _ _))))
      (Subgroup.subset_closure (Set.mem_insert _ _))
  have := he.countable
  let a : Ordinary S 0 := ⟨S.P,P,Window.zero _,Window.one e,e,
    Window.one_faces e,he,S.w,hw,ht⟩
  let d := Ordinary.iterate.{u,v,w} a
  refine ⟨⟨fun n => (d n).M,fun n => (d n).A,fun n => (d n).e,
    fun n => (Ordinary.growth.{u,v,w} (d n)).g,fun n => (d n).he,
    fun n => (Ordinary.growth.{u,v,w} (d n)).compat,fun n => (d n).gen,
    Piece.Arrow.id _,fun x => ⟨x,rfl⟩,rfl,?_,fun n => ⟨_,(d n).hx,(d n).tail⟩,
    fun n => (Ordinary.growth.{u,v,w} (d n)).solves⟩⟩
  intro x
  change e.left (S.F.e x) = e.right (S.F.e x)
  exact (congrArg e.left (S.F.right_eq x).symm).trans ((hb x).trans (hb.other x).symm)

end
end FreeCenter
