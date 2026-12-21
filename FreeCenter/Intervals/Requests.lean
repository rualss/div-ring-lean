module

public import FreeCenter.Intervals.Difference
public import FreeCenter.Intervals.Allocate

/-! All the equations of one middle interval are handled at once
for each v, along with all coefficients of a countable graded extension.
This is the countable assignment of `lem:diff` and `aux:schedule`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


instance units_countable (A : Type*) [Monoid A] [Countable A] : Countable Aˣ :=
  Function.Injective.countable (f := Units.val) (fun _ _ h => Units.ext h)

namespace Difference

variable {k : Type v} [Field k] {X M P Q : Piece.{u} k} {n : ℕ}

variable {B : Piece.{u} k} {ι : Type w} (A : Window X M n) (L : Window X P (n+1))
  (F : M.Arrow B) (x : ι → X.Eˣ)

/-- The first summand requests a difference equation, the second
a designated even unit of the enlarged graded middle. -/
abbrev Requests (M B : Piece.{u} k) (n : ℕ) := On M.E n ⊕ B.Eˣ

variable [Countable M.E] [Countable B.E]

def word (B : Piece.{u} k) [Countable B.E] (t : Bool) (j : ι) (r : On M.E n) :=
  reserve (x j) X.c (Allocation.index (Requests M B n) t (.inl r))

def batch : Piece.Batch P B ι (Requests M B n) where
  x j := umap (L.pt 0) (x j)
  a j := match j.2 with
    | .inl r => umap F.e (leftCoeff A r.val (word x B false j.1 r))
    | .inr _ => 1
  b j := match j.2 with
    | .inl r => umap F.e (rightCoeff A r.val (word x B true j.1 r))
    | .inr y => y
  d j := match j.2 with
    | .inl r => F.e (constant A r.val (word x B false j.1 r) (word x B true j.1 r))
    | .inr _ => 0

theorem batch_l (j : ι) (r : On M.E n) :
    (batch A L F x).rows.l (j,.inl r) = umap (L.pt 0) (word x B false j r) := by
  rw [word,map_reserve,L.square]
  rfl

theorem batch_h (j : ι) (r : On M.E n) :
    (batch A L F x).rows.h (j,.inl r) = umap (L.pt 0) (word x B true j r) := by
  rw [word,map_reserve,L.square]
  rfl

theorem batch_next (j : ι) :
    (batch A L F x).fresh j = umap (L.pt 0) (Allocation.next x X.c j) := by
  rw [Allocation.next,map_reserve,L.square]
  rfl

theorem covers [Nonempty ι] : (batch A L F x).rows.Covers F :=
  fun y => Or.inr ⟨(Classical.arbitrary ι, .inr y),rfl,rfl,rfl⟩

variable {L A F} {Z : Window X Q (n+2)} {e : M.Edge P} {f : P.Edge Q} {g : B.Arrow Q}

/-- `lem:diff`, simultaneous at all indices of the list. -/
theorem of_rows (he : A.Faces L e) (hf : L.Faces Z f)
    (hc : e.Compatible f (g.comp F)) (hs : (batch A L F x).rows.Solved f g)
    (j : ι) (r : On M.E n) :
    r.val.Holds (g.comp F).e.toRingHom (product (word x B false j r) (word x B true j r) Z r.val.d) := by
  apply solve _ _ _ he hf hc r.prop
  have hh := hs (j,.inl r)
  rw [batch_l,batch_h,umap_val,umap_val,hf.left _ (Nat.zero_le _),hf.left _ (Nat.zero_le _)] at hh
  exact hh

end Difference

namespace Piece

variable {k : Type v} [Field k] {X M P Q : Piece.{u} k} {n : ℕ}

variable {B : Piece.{u} k} {ι : Type w} (Z : Window X Q (n+2))

/-- A stronger form of the endpoint conclusion of `lem:diff`. For
each subgroup of allowed point words it gives two factors at exactly
the prescribed points, uniformly for all shifts b. -/
def Solves (g : M.Arrow Q) (H : ι → Subgroup X.Eˣ) : Prop :=
  ∀ j (r : Difference.On M.E n), ∃ l ∈ H j, ∃ h ∈ H j,
    r.val.Holds g.e.toRingHom (Difference.product l h Z r.val.d)

end Piece

namespace Difference

variable {k : Type v} [Field k] {ι : Type w} {X M P B : Piece.{max u v w} k} {n : ℕ}
  [Countable M.E] [Countable B.E] [Nonempty ι] {A : Window X M n}
  {L : Window X P (n+1)} {e : M.Edge P}

/-- Every countable graded middle extension embeds into the new
interval, which still solves every request over the original middle.
The new endpoint letters remain words in the very same subgroup. -/
theorem extend (he : A.Faces L e) (F : M.Arrow B) {x : ι → X.Eˣ}
    (ht : Transcendental k (P.c : P.E)) (hw : FreeLetters e.right (fun j => L.pt 0 (x j)))
    {H : ι → Subgroup X.Eˣ} (hc : ∀ j, X.c ∈ H j) (hx : ∀ j, x j ∈ H j) :
    ∃ (Q : Piece.{max u v w} k) (f : P.Edge Q) (g : B.Arrow Q) (Z : Window X Q (n+2)),
      L.Faces Z f ∧ e.Compatible f (g.comp F) ∧ f.Generates ∧
      Piece.Solves Z (g.comp F) H ∧
      FreeLetters f.right (fun j => Z.pt 0 (↑(Allocation.next x X.c j))) ∧
      ∀ j, Allocation.next x X.c j ∈ H j := by
  obtain ⟨Q,f,g,hg,hf,hs,hr⟩ := Piece.Batch.realize.{u,v,w,max u v w}
    (batch A L F x) e F ht hw (covers A L F x)
  let Z := L.grow f (he.agree hg)
  have hz : L.Faces Z f := L.grow_faces f _
  refine ⟨Q,f,g,Z,hz,hg,hf,?_,?_,fun j => reserve_mem (hx j) (hc j) _⟩
  · intro j r
    exact ⟨_,reserve_mem (hx j) (hc j) _,_,reserve_mem (hx j) (hc j) _,
      of_rows x he hz hg hs j r⟩
  · simpa only [batch_next,umap_val,hz.left 0 (Nat.zero_le _)] using hr

end Difference
end
end FreeCenter
