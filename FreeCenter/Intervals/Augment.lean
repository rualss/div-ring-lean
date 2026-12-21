module

public import FreeCenter.Trans.Linear
public import FreeCenter.Intervals.Requests

/-! Independent extra rows in the same interval as all difference
equations and graded systems, for `aux:schedule`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


namespace Piece

variable {k : Type v} [Field k] {M P B Q : Piece.{u} k}
  {ι κ J K : Type*}

namespace Rows

def inputs (L : Rows P B ι) (W : κ → P.Eˣ) : (ι ⊕ ι) ⊕ κ → P.E :=
  Sum.elim (Sum.elim (fun j => (L.l j : P.E)) (fun j => (L.h j : P.E))) fun j => (W j : P.E)

def attach (L : Rows P B ι) (R : Rows P M J) (F : M.Arrow B) : Rows P B (ι ⊕ J) :=
  ⟨Sum.elim L.l R.l, Sum.elim L.h R.h,
    Sum.elim L.a (umap F.e ∘ R.a), Sum.elim L.b (umap F.e ∘ R.b), Sum.elim L.d (F.e ∘ R.d)⟩

theorem attach_free (e : M.Edge P) (F : M.Arrow B)
    {L : Rows P B ι} {R : Rows P M J} {W : κ → P.Eˣ} {Y : K → P.Eˣ}
    (h : FreeLetters e.right (Sum.elim (L.inputs W) (R.inputs Y))) :
    (L.attach R F).Free e (Sum.elim W Y) := by
  let a : ((ι ⊕ J) ⊕ (ι ⊕ J)) ⊕ (κ ⊕ K) → ((ι ⊕ ι) ⊕ κ) ⊕ ((J ⊕ J) ⊕ K)
    | .inl (.inl (.inl i)) => .inl (.inl (.inl i))
    | .inl (.inl (.inr i)) => .inr (.inl (.inl i))
    | .inl (.inr (.inl i)) => .inl (.inl (.inr i))
    | .inl (.inr (.inr i)) => .inr (.inl (.inr i))
    | .inr (.inl i) => .inl (.inr i)
    | .inr (.inr i) => .inr (.inr i)
  have ha : Function.Injective a := by
    rintro (((i | i) | (i | i)) | (i | i)) (((j | j) | (j | j)) | (j | j)) <;> simp [a]
  unfold Free RowFree
  convert h.reindex a ha using 1
  funext p
  rcases p with (((i | i) | (i | i)) | (i | i)) <;> rfl

theorem attach_solved {F : M.Arrow B} {f : P.Edge Q} {g : B.Arrow Q}
    {L : Rows P B ι} {R : Rows P M J} (h : (L.attach R F).Solved f g) :
    L.Solved f g ∧ R.Solved f (g.comp F) :=
  ⟨fun j => h (.inl j), fun j => h (.inr j)⟩

theorem Covers.attach {F : M.Arrow B} {L : Rows P B ι} (h : L.Covers F) (R : Rows P M J) :
    (L.attach R F).Covers F := by
  intro p
  rcases h p with h | ⟨j,hj⟩
  · exact Or.inl h
  · exact Or.inr ⟨.inl j,hj⟩

end Rows

namespace Batch

variable [Countable J]

theorem more {e : M.Edge P} {y : κ → P.E} (L : Batch P B ι J)
    (ht : Transcendental k (P.c : P.E))
    (hf : FreeLetters e.right (Sum.elim (fun j => (L.x j : P.E)) y)) :
    FreeLetters e.right (Sum.elim (L.rows.inputs L.fresh) y) := by
  let S := letterField e.right (fun j => (L.x j : P.E))
  have hm (j : ι) (n) : (↑(reserve (L.x j) P.c n) : P.E) ∈ S := by
    change Units.coeHom P.E (reserve (L.x j) P.c n) ∈ S
    rw [map_reserve]
    apply reserve_mem
    · exact Subfield.subset_closure (Or.inr ⟨j,rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨_,congrArg Units.val e.right_square⟩)
  refine hf.keep (L.free e ht hf.left_of_sum) ?_
  rintro ((p | p) | j)
  · exact hm p.1 (Allocation.index J false p.2)
  · exact hm p.1 (Allocation.index J true p.2)
  · exact hm j 0

end Batch

end Piece

namespace Difference

universe t

variable {k : Type v} [Field k] {ι : Type w} {J : Type z} {κ : Type t}
  {X M P B : Piece.{max u v w z t} k} {n : ℕ}
  [Countable M.E] [Countable B.E] [Nonempty ι] {A : Window X M n}
  {L : Window X P (n+1)} {e : M.Edge P}

/-- The exact result of a scheduled step, with an arbitrary family of
extra rows and both directions of the reserve invariant. -/
theorem augment (he : A.Faces L e) (F : M.Arrow B) {x : ι → X.Eˣ} (R : Piece.Rows P M J)
    (y : κ → X.Eˣ) (ht : Transcendental k (P.c : P.E))
    (hw : FreeLetters e.right (Sum.elim (fun j => L.pt 0 (x j))
      (R.inputs (fun j => umap (L.pt 0) (y j)))))
    {H : ι → Subgroup X.Eˣ} (hc : ∀ j, X.c ∈ H j) (hx : ∀ j, x j ∈ H j) :
    ∃ (Q : Piece.{max u v w z t} k) (f : P.Edge Q) (g : B.Arrow Q) (Z : Window X Q (n+2)),
      L.Faces Z f ∧ e.Compatible f (g.comp F) ∧ f.Generates ∧
      Piece.Solves Z (g.comp F) H ∧ R.Solved f (g.comp F) ∧
      FreeLetters f.right (Sum.elim (fun j => Z.pt 0 (↑(Allocation.next x X.c j)))
        (fun j => Z.pt 0 (y j))) ∧
      FreeLetters f.left (fun j => Q.θ (Z.pt 0 (y j))) ∧
      ∀ j, Allocation.next x X.c j ∈ H j := by
  let T := batch A L F x
  let Y := fun j => umap (L.pt 0) (y j)
  have hu : (T.rows.attach R F).Free e (Sum.elim T.fresh Y) :=
    Piece.Rows.attach_free e F (T.more ht hw)
  obtain ⟨Q,f,g,hg,hf,hs,hr,hl⟩ :=
    Piece.step.{u,v,max u v w z t,max w t} e F _ _ hu ((covers A L F x).attach R)
  let Z := L.grow f (he.agree hg)
  have hz : L.Faces Z f := L.grow_faces f _
  obtain ⟨hd,hR⟩ := Piece.Rows.attach_solved hs
  refine ⟨Q,f,g,Z,hz,hg,hf,?_,hR,?_,?_,fun j => reserve_mem (hx j) (hc j) _⟩
  · intro j r
    exact ⟨_,reserve_mem (hx j) (hc j) _,_,reserve_mem (hx j) (hc j) _,
      of_rows x he hz hg hd j r⟩
  · convert hr using 1
    funext p
    rcases p with j | j
    · simp only [Sum.elim_inl,T,batch_next,umap_val,hz.left 0 (Nat.zero_le _)]
    · exact (hz.left _ (Nat.zero_le _) _).symm
  · convert hl.reindex Sum.inr Sum.inr_injective using 1
    funext j
    exact congrArg Q.θ (hz.left 0 (Nat.zero_le _) _).symm

end Difference

end
end FreeCenter
