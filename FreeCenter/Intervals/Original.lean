module

public import FreeCenter.Intervals.Sequence

/-! The interval construction on the original Ω of `con:segments`.
It includes all three ordinary row types from `lem:relations`,
`lem:diff`, and `aux:schedule`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


variable {k : Type v} [Field k] {ι : Type w}

/-- The version of the induction using precisely the original
singleton Ω and the ordinary word reserve, before the §9 enlargement. -/
structure Ordinary (S : Start.{u,v,w} k ι) (n : ℕ) where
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
  tail : FreeLetters e.right (fun j => L.pt 0 (x j))

attribute [instance] Ordinary.cm Ordinary.cp

namespace Ordinary

variable {S : Start.{u,v,w} k ι} {n : ℕ} (a : Ordinary S n)

theorem trans : Transcendental k (a.P.c : a.P.E) := by
  rw [← a.L.square 0,umap_val]
  exact (transcendental_map_iff _).mpr (S.F.edge.trans S.trans)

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

  tail : FreeLetters f.right (fun j => Z.pt 0 (↑(Allocation.next a.x S.P.c j)))

  words : ∀ j, Allocation.next a.x S.P.c j ∈ S.words j

def Successor.stage {a : Ordinary S n} (b : a.Successor) : Ordinary S (n+1) where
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

section Iterate

variable {T : Start.{max u v w,v,w} k ι} [Nonempty ι]

theorem next_exists (b : Ordinary T n) : Nonempty b.Successor := by
  obtain ⟨R,hr⟩ := Piece.realize b.M
  obtain ⟨Q,f,g,Z,hZ,hg,hf,hs,ht,hw⟩ :=
    Difference.extend.{u,v,w} b.he R.i b.trans b.tail T.c_word b.hx
  exact ⟨⟨Q,f,g.comp R.i,Z,hZ,hg,hf,hr.up g,hs,ht,hw⟩⟩

def advance (b : Ordinary T n) : b.Successor :=
  Classical.choice (next_exists.{u,v,w} b)

/-- Primitive recursion starts immediately after the two special rows.
The middle of the successor is definitionally the previous left window. -/
def run (b : Ordinary T 1) : ∀ n : ℕ, Ordinary T (n+1)
  | 0 => b
  | m+1 => (advance.{u,v,w} (run b m)).stage

end Iterate
end Ordinary

namespace Start

variable (S : Start.{max u v w,v,w} k ι) [Nonempty ι] [Countable S.P.E]

/-- Simultaneous construction, including an independently prescribed
countable extension R. No property of the eventual union is assumed. -/
theorem original (R : Piece.Ext S.P) :
    ∃ (I : IntervalChain S) (g : R.Q.Arrow (I.D 2)),
      ∀ x, g.d (R.i.d x) = (I.mid 0).d (I.point.d x) := by
  obtain ⟨P,e,b,hb,he,hp,ht⟩ := first.{u,v,w} S
  obtain ⟨B,hB,k',hk⟩ := Piece.realize_over S.P R
  have hw : FreeLetters e.right (Sum.elim (fun j => (Window.one e).pt 0 (S.rest j))
      ((S.extractBatch e).rows.inputs (fun _ : Empty => (1 : P.Eˣ)))) := by
    have hh := (S.extractBatch e).free e (e.trans (S.F.edge.trans S.trans)) ht
    let m : ι ⊕ ((ι × Unit ⊕ ι × Unit) ⊕ Empty) → (ι × Unit ⊕ ι × Unit) ⊕ ι
      | .inl j => .inr j
      | .inr (.inl p) => .inl p
      | .inr (.inr p) => p.elim
    have hm : Function.Injective m := by
      rintro (a | b | c) (a' | b' | c') <;> first | contradiction | simp [m]
    unfold Piece.Rows.Free RowFree at hh
    convert hh.reindex m hm using 1
    funext p
    rcases p with j | p | p
    · exact congrArg Units.val (S.batch_rest e j).symm
    · rfl
    · exact p.elim
  obtain ⟨Q,f,g,Z,hZ,hg,hf,hs,hr,ht',_,hx⟩ :=
    Difference.augment.{u,v,w,w,0} (Window.one_faces e) B.i (S.extractBatch e).rows
      (fun _ : Empty => 1) (e.trans (S.F.edge.trans S.trans)) (by
        simpa only [map_one] using hw) S.c_word S.rest_word
  have hex := S.solved_extraction hr
  have hfree : FreeLetters (g.comp B.i).e
      (fun p : ι × Bool => f.left (e.left (S.extra p.2 p.1))) := by
    rw [← show f.left.comp e.right = (g.comp B.i).e from AlgHom.ext hg]
    exact (freeLetters_map_iff f.left _ _).mpr (S.extra_free e ht)
  have : Countable P.E := he.countable
  have : Countable Q.E := hf.countable
  let a : Ordinary S 1 := ⟨P,Q,Window.one e,Z,f,hZ,hf,_,hx,FreeLetters.left_of_sum ht'⟩
  let r := Ordinary.run.{u,v,w} a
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
    | n+1 => (Ordinary.advance.{u,v,w} (r n)).g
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
  let I : IntervalChain S :=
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
        · exact (Ordinary.advance.{u,v,w} (r n)).compat
      realizes := by
        rintro (_ | n)
        · exact hB.up g
        · exact (Ordinary.advance.{u,v,w} (r n)).realizes
      solves := by
        rintro (_ | n)
        · exact hs
        · exact (Ordinary.advance.{u,v,w} (r n)).solves
      reserve := by
        rintro (_ | n)
        · refine ⟨S.w,fun j => ?_,ht⟩
          exact mul_mem (mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
            (Subgroup.subset_closure (Or.inr (Set.mem_insert _ _))))
            (Subgroup.subset_closure (Set.mem_insert _ _))
        · exact ⟨(r n).x,(r n).hx,(r n).tail⟩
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


end Start
end
end FreeCenter
