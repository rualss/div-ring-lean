module

public import FreeCenter.Intervals.State

/-! A single sequence of intervals meeting all requirements. The
half-integral and integral centers use the same maps on their overlaps.
See `con:segments`, `lem:relations`, `lem:diff`, `aux:schedule`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open FreeCenter.Trans

variable {k : Type v} [Field k] {ι : Type w}

/-- All normalized windows [0,n]. The graded arrows span two steps
because their centers agree. -/
structure IntervalChain (S : Start.{u,v,w} k ι) where
  D : ℕ → Piece.{u} k
  [countable : ∀ n, Countable (D n).E]
  W : ∀ n, Window S.P (D n) n
  edge : ∀ n, (D n).Edge (D (n+1))
  mid : ∀ n, (D n).Arrow (D (n+2))
  faces : ∀ n, (W n).Faces (W (n+1)) (edge n)
  compat : ∀ n, (edge n).Compatible (edge (n+1)) (mid n)
  gen : ∀ n, (edge n).Generates
  realizes : ∀ n, (mid n).Realizes
  solves : ∀ n, Piece.Solves (W (n+2)) (mid n) S.words
  reserve : ∀ n, ∃ x : ι → S.P.Eˣ,
    (∀ j, x j ∈ S.words j) ∧ FreeLetters (edge n).right (fun j => (W (n+1)).pt 0 (x j))
  point : S.P.Arrow (D 0)
  point_onto : Function.Surjective point.d
  point_eq : point.e = (W 0).pt 0
  fixed : ∀ a, (W 1).pt 0 (S.F.e a) = (W 1).pt 1 (S.F.e a)
  positive : ∀ j, umap ((W 1).pt 0) (S.U j) ^ 2 * (D 1).c *
    umap (((W 1).pt 0).comp S.F.e) (S.a j * S.M.c) *
    umap ((W 1).pt 1) (S.U j) * umap (((W 1).pt 0).comp S.F.e)
      (S.M.reflect (S.a j) * S.M.c) = 1
  extract : ∀ j, (D 2).reflect (umap ((W 2).pt 0) (S.extra true j)) =
    umap (((W 2).pt 1).comp S.F.e) (S.a j) ^ (-2 : ℤ) *
    umap ((W 2).pt 0) (S.extra false j) * umap (((W 2).pt 1).comp S.F.e) (S.a j) ^ 3
  extra_free : FreeLetters (mid 0).e (fun p : ι × Bool => (W 2).pt 0 (S.extra p.2 p.1))

attribute [instance] IntervalChain.countable

/-- The extra pairs and assignments for §9 on the same interval chain. -/
structure Intervals (S : Start.{u,v,w} k ι) extends IntervalChain S where
  z : Label → S.P.Eˣ
  done : ∀ n, Done z (W (n+1)) (W (n+2)) (edge (n+1)) (edge (n+2)) (mid (n+1))
  spare : ∀ n, FreeLetters (edge n).right
    (fun p => (W (n+1)).pt 0 (pair (X := S.P) z n p))
  back : ∀ n, Back (X := S.P) (M := D n) z n (W (n+1)) (edge n).left


namespace Intervals

variable {S : Start.{u,v,w} k ι} (I : Intervals S)

/-- A further countable graded diagram at the point, in particular
the permutation of the graph sequence in lines 1229–1232. -/
def Includes (R : Piece.Ext S.P) : Prop :=
  ∃ g : R.Q.Arrow (I.D 2), ∀ x, g.d (R.i.d x) = (I.mid 0).d (I.point.d x)

theorem squares (n : ℕ) (x : (I.D n).E) :
    (I.edge (n+1)).left ((I.edge n).right x) = (I.edge (n+1)).right ((I.edge n).left x) :=
  (I.compat n).square x

theorem point_middle (n j) (hj : j ≤ n) (x : S.P.E) :
    (I.mid n).e ((I.W n).pt j x) = (I.W (n+2)).pt (j+1) x :=
  (I.faces n).middle (I.faces (n+1)) (I.compat n) j hj x

end Intervals

namespace Start

variable (S : Start.{max u v w,v,w} k ι) [Nonempty ι] [Countable S.P.E]

/-- Simultaneous construction, including an independently prescribed
countable extension R. No property of the eventual union is assumed. -/
theorem intervals {z : Label → S.P.Eˣ} (hz : S.Fresh z) (R : Piece.Ext S.P) :
    ∃ I : Intervals S, I.Includes R := by
  obtain ⟨P,e,b,hb,he,hp,ht,hr⟩ := fresh_first.{u,v,w} S hz
  obtain ⟨B,hB,k',hk⟩ := Piece.realize_over S.P R
  obtain ⟨Q,f,g,Z,hZ,hg,hf,hs,hex,hfree,ht',hr',hx⟩ :=
    fresh_second.{u,v,w} S B.i ht
  have : Countable P.E := he.countable
  have : Countable Q.E := hf.countable
  let a : Stage S z 1 := ⟨P,Q,Window.one e,Z,f,hZ,hf,_,hx,ht',hr'⟩
  let r := Stage.run.{u,v,w} a
  let d : ℕ → Piece.{max u v w} k
    | 0 => S.P
    | n+1 => (r n).M
  let W : ∀ n, Window S.P (d n) n
    | 0 => Window.zero S.P
    | n+1 => (r n).A
  let edge : ∀ n, (d n).Edge (d (n+1))
    | 0 => e
    | n+1 => (r n).e
  let mid : ∀ n, (d n).Arrow (d (n+2))
    | 0 => g.comp B.i
    | n+1 => (Stage.advance.{u,v,w} (r n)).g
  have ha (x) : e.left (S.F.e x) = b.e x := by
    rw [← S.F.right_eq]
    exact hb x
  have eq0 : (W 1).pt 0 = e.left := rfl
  have eq1 : (W 1).pt 1 = e.right := rfl
  have eq2 : (W 2).pt 0 = f.left.comp e.left :=
    AlgHom.ext fun x => (hZ.left 0 (Nat.zero_le _) x).symm
  have eq3 : (W 2).pt 1 = (g.comp B.i).e :=
    AlgHom.ext fun x => ((Window.one_faces e).middle hZ hg 0 le_rfl x).symm
  have cnt : ∀ n, Countable (d n).E
    | 0 => inferInstanceAs (Countable S.P.E)
    | n+1 => (r n).cm
  let I : Intervals S :=
    { D := d
      countable := cnt
      W := W
      edge := edge
      mid := mid
      gen := by rintro (_ | n); exact he; exact (r n).gen
      faces := by rintro (_ | n); exact Window.one_faces e; exact (r n).he
      compat := by
        rintro (_ | n)
        · exact hg
        · exact (Stage.advance.{u,v,w} (r n)).compat
      realizes := by
        rintro (_ | n)
        · exact hB.up g
        · exact (Stage.advance.{u,v,w} (r n)).realizes
      solves := by
        rintro (_ | n)
        · exact hs
        · exact (Stage.advance.{u,v,w} (r n)).solves
      reserve := by
        rintro (_ | n)
        · refine ⟨S.w,fun j => ?_,FreeLetters.left_of_sum ht⟩
          exact mul_mem (mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
            (Subgroup.subset_closure (Or.inr (Set.mem_insert _ _))))
            (Subgroup.subset_closure (Set.mem_insert _ _))
        · exact ⟨(r n).x,(r n).hx,FreeLetters.left_of_sum (r n).tail⟩
      z := z
      done := fun n => (Stage.advance.{u,v,w} (r n)).done
      spare := by
        rintro (_ | n)
        · exact (FreeLetters.swap ht).left_of_sum
        · exact (r n).spare
      back := by rintro (_ | n); exact hr; exact (r n).back
      point := Piece.Arrow.id _
      point_onto := fun x => ⟨x,rfl⟩
      point_eq := rfl
      fixed := fun x => (ha x).trans (hb.other x).symm
      positive := by
        intro j
        have h : ((W 1).pt 0).comp S.F.e = b.e := AlgHom.ext ha
        rw [h,eq0,eq1]
        exact hp j
      extract := by
        intro j
        rw [eq2,eq3]
        exact hex j
      extra_free := by
        rw [eq2]
        exact hfree }
  exact ⟨I,g.comp k',fun x => congrArg g.d (hk x)⟩


/-- `aux:schedule`. Add the future pairs at the point, and amalgamate
the countable diagram R with this extension. The embedding of R in the
resulting length-two interval agrees on every original point element. -/
theorem scheduled (R : Piece.Ext S.P) :
    ∃ (Q : Piece.{max u v w} k) (j : S.P.Arrow Q) (I : Intervals (S.extend j))
      (g : R.Q.Arrow (I.D 2)), ∀ x, g.d (R.i.d x) = (I.mid 0).d (I.point.d (j.d x)) := by
  obtain ⟨Q,hQ,j,z,_,hz⟩ := Trans.point_extension.{max u w,v} S.P
  let T : Piece.Ext S.P := ⟨Q,j⟩
  obtain ⟨U,⟨a,ha⟩,⟨b,hb⟩⟩ := R.joint T
  let X : Piece.Ext (S.extend j).P := ⟨U.Q,b⟩
  obtain ⟨I,g,hg⟩ := intervals.{u,v,w} (S.extend j) (S.fresh_extend j z hz) X
  refine ⟨Q,j,I,g.comp a,fun x => ?_⟩
  exact (congrArg g.d ((ha x).trans (hb x).symm)).trans (hg _)

end Start
end
end FreeCenter
