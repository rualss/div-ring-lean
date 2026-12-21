module

public import FreeCenter.Trans.Fresh

/-! Base of the simultaneous induction in `aux:schedule`. The two
rows of `lem:relations` use the same intervals as the first requests
of `lem:diff` and the future `prop:trans` letters. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


namespace Start

open FreeCenter.Trans

variable {k : Type v} [Field k] {ι : Type w} (S : Start.{u,v,w} k ι)

def words (j : ι) := Subgroup.closure {S.U j,umap S.F.e (S.β j),S.P.c}

theorem c_word (j : ι) : S.P.c ∈ S.words j := Subgroup.subset_closure (by simp)

theorem rest_word (j : ι) : S.rest j ∈ S.words j := by
  apply reserve_mem _ (S.c_word j)
  exact mul_mem (mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
    (Subgroup.subset_closure (Or.inr (Set.mem_insert _ _))))
    (Subgroup.subset_closure (Set.mem_insert _ _))

def Positive {P : Piece.{u} k} (e : S.P.Edge P) (g : S.M.Arrow P) : Prop :=
  ∀ j, umap e.left (S.U j) ^ 2 * P.c * umap g.e (S.a j * S.M.c) *
    umap e.right (S.U j) * umap g.e (S.M.reflect (S.a j) * S.M.c) = 1

def Extraction {P Q : Piece.{u} k} (e : S.P.Edge P) (f : P.Edge Q) (g : S.P.Arrow Q) : Prop :=
  ∀ j, Q.reflect (umap (f.left.comp e.left) (S.extra true j)) =
    umap (g.e.comp S.F.e) (S.a j) ^ (-2 : ℤ) *
    umap (f.left.comp e.left) (S.extra false j) * umap (g.e.comp S.F.e) (S.a j) ^ 3

theorem fresh_first (S : Start.{max u v w,v,w} k ι) {z : Label → S.P.Eˣ}
    (h : S.Fresh z) :
    ∃ (P : Piece.{max u v w} k) (e : S.P.Edge P) (g : S.M.Arrow P),
      S.F.edge.Compatible e g ∧ e.Generates ∧ S.Positive e g ∧
      Tail (X := S.P) (M := S.P) z 0 (Window.one e) e.right S.w ∧
      Back (X := S.P) (M := S.P) z 0 (Window.one e) e.left := by
  obtain ⟨P,e,g,hc,hg,hs,hr,hl⟩ := Piece.step.{u,v,w,w} S.F.edge (Piece.Arrow.id _)
    S.rows _ h (fun x => Or.inl (RingHom.mem_fieldRange.mpr ⟨x,rfl⟩))
  refine ⟨P,e,g,hc,hg,S.positive _ _ hc hs,?_,?_⟩
  · unfold Tail
    convert hr using 1
    funext p
    rcases p with j | j <;> rfl
  · exact hl.reindex Sum.inr Sum.inr_injective

theorem prep_second {P : Piece.{u} k} {e : S.P.Edge P} {z : Label → S.P.Eˣ}
    (h : Tail (X := S.P) (M := S.P) z 0 (Window.one e) e.right S.w) :
    FreeLetters e.right (Sum.elim (fun j => (Window.one e).pt 0 (S.rest j))
      ((S.extractBatch e).rows.inputs
        (fun j => umap ((Window.one e).pt 0) (pair (X := S.P) z 1 j)))) := by
  let L := S.extractBatch e
  let w := fun p => e.left (pair (X := S.P) z 0 p)
  have he := L.more (e := e) (y := w) (e.trans (S.F.edge.trans S.trans)) h
  let t : ι ⊕ ((ι × Unit ⊕ ι × Unit) ⊕ PairIndex) →
      ((ι × Unit ⊕ ι × Unit) ⊕ ι) ⊕ PairIndex
    | .inl j => .inl (.inr j)
    | .inr (.inl p) => .inl (.inl p)
    | .inr (.inr p) => .inr ((p.1.1+1,p.1.2),p.2)
  have ht : Function.Injective t := by
    rintro (a | b | ⟨⟨d,r⟩,s⟩) (a' | b' | ⟨⟨d',r'⟩,s'⟩) <;> simp [t]
  convert he.reindex t ht using 1
  funext p
  rcases p with j | p | p
  · exact congrArg Units.val (S.batch_rest e j).symm
  · rfl
  · exact congrArg (fun u : S.P.Eˣ => e.left u) (pair_succ (X := S.P) z 0 p)

theorem solved_extraction {P Q : Piece.{u} k} {e : S.P.Edge P} {f : P.Edge Q} {g : S.P.Arrow Q}
    (h : (S.extractBatch e).rows.Solved f g) : S.Extraction e f g := by
  intro j
  have hr := h.unit (j,()) rfl
  rw [S.batch_h,S.batch_l] at hr
  change _ = umap g.e (umap S.F.e (S.a j) ^ (-2 : ℤ)) * _ *
      umap g.e (umap S.F.e (S.a j) ^ 3) at hr
  rw [map_zpow,map_pow] at hr
  exact hr

theorem fresh_second (S : Start.{max u v w,v,w} k ι) [Nonempty ι] [Countable S.P.E]
    {P B : Piece.{max u v w} k} [Countable B.E] (F : S.P.Arrow B)
    {e : S.P.Edge P} {z : Label → S.P.Eˣ}
    (h : Tail (X := S.P) (M := S.P) z 0 (Window.one e) e.right S.w) :
    ∃ (Q : Piece.{max u v w} k) (f : P.Edge Q) (g : B.Arrow Q) (Z : Window S.P Q 2),
      (Window.one e).Faces Z f ∧ e.Compatible f (g.comp F) ∧ f.Generates ∧
      Piece.Solves Z (g.comp F) S.words ∧ S.Extraction e f (g.comp F) ∧
      FreeLetters (g.comp F).e (fun p : ι × Bool => f.left (e.left (S.extra p.2 p.1))) ∧
      Tail (X := S.P) (M := P) z 1 Z f.right (Allocation.next S.rest S.P.c) ∧
      Back (X := S.P) (M := P) z 1 Z f.left ∧
      ∀ j, Allocation.next S.rest S.P.c j ∈ S.words j := by
  obtain ⟨Q,f,g,Z,hZ,hg,hf,hs,hr,htail,hback,hnext⟩ :=
    Difference.augment.{u,v,w,w,0} (Window.one_faces e) F (S.extractBatch e).rows
      (pair (X := S.P) z 1) (e.trans (S.F.edge.trans S.trans)) (S.prep_second h)
      S.c_word S.rest_word
  refine ⟨Q,f,g,Z,hZ,hg,hf,hs,S.solved_extraction hr,?_,htail,hback,hnext⟩
  have he' : f.left.comp e.right = (g.comp F).e := AlgHom.ext hg
  rw [← he']
  exact (freeLetters_map_iff f.left _ _).mpr (S.extra_free e (FreeLetters.left_of_sum h))

end Start
end
end FreeCenter
