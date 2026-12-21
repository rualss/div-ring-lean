module

public import FreeCenter.Intervals.Allocate
public import FreeCenter.Initial.Base

/-! The two compatible assignments in `lem:relations`. They are
constructed on the first two nontrivial intervals. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

namespace Piece

variable {k : Type v} [Field k] {P : Piece.{u} k} {Q : Piece.{w} k}

theorem Edge.trans (f : P.Edge Q) (h : Transcendental k (P.c : P.E)) :
    Transcendental k (Q.c : Q.E) := by
  rw [← f.square,umap_val]
  exact (transcendental_map_iff f.left).mpr h

end Piece

namespace Start

variable {k : Type v} [Field k] {ι : Type w} (S : Start.{u,v,w} k ι)

def extra (t : Bool) (j : ι) := reserve (S.w j) S.P.c (Allocation.index Unit t ())
def rest (j : ι) := reserve (S.w j) S.P.c 0

/-- All the displayed words stay in the subgroup for that single v. -/
theorem extra_word (t : Bool) (j : ι) :
    S.extra t j ∈ Subgroup.closure {S.U j,umap S.F.e (S.β j),S.P.c} := by
  apply reserve_mem
  · exact mul_mem (mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
      (Subgroup.subset_closure (Or.inr (Set.mem_insert _ _))))
      (Subgroup.subset_closure (Set.mem_insert _ _))
  · exact Subgroup.subset_closure (by simp)

variable {P : Piece.{u} k} (e : S.P.Edge P)

def extractBatch : Piece.Batch P S.P ι Unit where
  x j := umap e.left (S.w j)
  a p := (umap S.F.e (S.a p.1)) ^ (-2 : ℤ)
  b p := (umap S.F.e (S.a p.1)) ^ 3
  d _ := 0

theorem batch_l (j : ι) :
    (S.extractBatch e).rows.l (j,()) = umap e.left (S.extra false j) := by
  rw [extra,map_reserve,e.square]
  rfl

theorem batch_h (j : ι) :
    (S.extractBatch e).rows.h (j,()) = umap e.left (S.extra true j) := by
  rw [extra,map_reserve,e.square]
  rfl

theorem batch_rest (j : ι) : (S.extractBatch e).fresh j = umap e.left (S.rest j) := by
  rw [rest,map_reserve,e.square]
  rfl

theorem extra_free (hw : FreeLetters e.right (fun j => e.left (S.w j))) :
    FreeLetters e.right (fun p : ι × Bool => e.left (S.extra p.2 p.1)) := by
  have ht := e.trans (S.F.edge.trans S.trans)
  have he := (S.extractBatch e).free e ht hw
  let m : ι × Bool → ((ι × Unit ⊕ ι × Unit) ⊕ ι)
    | (j,false) => .inl (.inl (j,()))
    | (j,true) => .inl (.inr (j,()))
  have hm : Function.Injective m := by
    rintro ⟨j,_ | _⟩ ⟨l,_ | _⟩ <;> simp [m]
  unfold Piece.Rows.Free RowFree at he
  convert he.reindex m hm using 1
  funext p
  rcases p with ⟨j,_ | _⟩
  · exact congrArg Units.val (S.batch_l e j).symm
  · exact congrArg Units.val (S.batch_h e j).symm

/-- The second reflection is taken about the point in the middle.
The first reserve is used for the row and a new joint reserve. -/
theorem second (S : Start.{max u v w,v,w} k ι) {P : Piece.{max u v w} k} (e : S.P.Edge P)
    (hw : FreeLetters e.right (fun j => e.left (S.w j))) :
    ∃ (Q : Piece.{max u v w} k) (f : P.Edge Q) (g : S.P.Arrow Q),
      e.Compatible f g ∧ f.Generates ∧
      (∀ j, Q.reflect (umap (f.left.comp e.left) (S.extra true j)) =
        umap (g.e.comp S.F.e) (S.a j) ^ (-2 : ℤ) *
        umap (f.left.comp e.left) (S.extra false j) * umap (g.e.comp S.F.e) (S.a j) ^ 3) ∧
      FreeLetters g.e (fun p : ι × Bool => f.left (e.left (S.extra p.2 p.1))) ∧
      FreeLetters f.right (fun j => f.left (e.left (S.rest j))) := by
  obtain ⟨Q,f,g,hc,hg,hs,hf⟩ := Piece.Batch.realize.{u,v,w,0} (S.extractBatch e) e
    (Piece.Arrow.id _) (e.trans (S.F.edge.trans S.trans)) hw
    (fun x => Or.inl (RingHom.mem_fieldRange.mpr ⟨x,rfl⟩))
  refine ⟨Q,f,g,hc,hg,?_,?_,?_⟩
  · intro j
    have hr := hs.unit (j,()) rfl
    rw [S.batch_h,S.batch_l] at hr
    change _ = umap g.e (umap S.F.e (S.a j) ^ (-2 : ℤ)) * _ *
      umap g.e (umap S.F.e (S.a j) ^ 3) at hr
    rw [map_zpow,map_pow] at hr
    exact hr
  · have he : f.left.comp e.right = g.e := AlgHom.ext hc
    rw [← he]
    exact (freeLetters_map_iff f.left _ _).mpr (S.extra_free e hw)
  · simpa only [S.batch_rest,umap_val] using hf

/-- `lem:relations`, with the same two steps, base point, middle
embeddings and parameter family throughout. The words are given by
extra at false and true, and are free together over the middle. -/
theorem relations (S : Start.{max u v w,v,w} k ι) :
    ∃ (P Q : Piece.{max u v w} k) (e : S.P.Edge P) (b : S.M.Arrow P)
      (f : P.Edge Q) (g : S.P.Arrow Q),
      S.F.edge.Compatible e b ∧ e.Generates ∧ e.Compatible f g ∧ f.Generates ∧
      (∀ j, umap e.left (S.U j) ^ 2 * P.c * umap b.e (S.a j * S.M.c) *
        umap e.right (S.U j) * umap b.e (S.M.reflect (S.a j) * S.M.c) = 1) ∧
      (∀ j, Q.reflect (umap (f.left.comp e.left) (S.extra true j)) =
        umap (g.e.comp S.F.e) (S.a j) ^ (-2 : ℤ) *
        umap (f.left.comp e.left) (S.extra false j) * umap (g.e.comp S.F.e) (S.a j) ^ 3) ∧
      FreeLetters g.e (fun p : ι × Bool => f.left (e.left (S.extra p.2 p.1))) ∧
      FreeLetters f.right (fun j => f.left (e.left (S.rest j))) := by
  obtain ⟨P,e,b,hb,he,hp,hw⟩ := Start.first.{u,v,w} S
  obtain ⟨Q,f,g,hg,hf,hr⟩ := Start.second.{u,v,w} S e hw
  exact ⟨P,Q,e,b,f,g,hb,he,hg,hf,hp,hr⟩

end Start

namespace Initial

open SkewGroup FreeAction

attribute [local instance] onRows onFirst onLetters onLetters_comm

/-- `lem:relations` on the Ω and K of `con:initial`, for the given
subset of nonidentity words with free and disjoint orbits. -/
theorem relations (k : Type v) (C : Type u) (G : Type z) {α : Type w} [Field k]
    [DivisionRing C] [Algebra k C] [CommGroup G] [Module.Free ℤ (Additive G)] [MulAction G α]
    (V : Set (FreeGroup α)) (hv : Representatives G (fun j : V => j.val)) :
    let _ := uniqueProds_of_free G
    let T := initialTower k C G α
    let S := start T (fun j : V => j.val) hv
    ∃ (P Q : Piece.{max u v w z} k) (e : S.P.Edge P) (b : S.M.Arrow P)
      (f : P.Edge Q) (g : S.P.Arrow Q),
      S.F.edge.Compatible e b ∧ e.Generates ∧ e.Compatible f g ∧ f.Generates ∧
      (∀ j, umap e.left (S.U j) ^ 2 * P.c * umap b.e (S.a j * S.M.c) *
        umap e.right (S.U j) * umap b.e (S.M.reflect (S.a j) * S.M.c) = 1) ∧
      (∀ j, Q.reflect (umap (f.left.comp e.left) (S.extra true j)) =
        umap (g.e.comp S.F.e) (S.a j) ^ (-2 : ℤ) *
        umap (f.left.comp e.left) (S.extra false j) * umap (g.e.comp S.F.e) (S.a j) ^ 3) ∧
      FreeLetters g.e (fun p : V × Bool => f.left (e.left (S.extra p.2 p.1))) ∧
      FreeLetters f.right (fun j => f.left (e.left (S.rest j))) := by
  let _ := uniqueProds_of_free G
  exact Start.relations.{max u z,v,w} (start (initialTower k C G α) _ hv)

end Initial

end
end FreeCenter
