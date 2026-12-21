module

public import FreeCenter.Intervals.Positive

/-! Assigning independent words to arbitrary countable lists of rows.
This implements lines 682–686 and is reused for `aux:schedule`. -/

@[expose] public section

namespace FreeCenter

universe u v w z v'

noncomputable section

namespace Allocation

variable (J : Type*) [Countable J]

/-- Index zero remains available for the next interval. -/
def index (t : Bool) (j : J) : ℕ :=
  (Countable.exists_injective_nat (Bool × J)).choose (t,j) + 1

theorem index_ne (t : Bool) (j : J) : index J t j ≠ 0 := Nat.succ_ne_zero _

theorem index_iff (t s : Bool) (j l : J) :
    index J t j = index J s l ↔ t = s ∧ j = l := by
  rw [index,index,Nat.add_right_cancel_iff,(Countable.exists_injective_nat
    (Bool × J)).choose_spec.eq_iff,Prod.mk.injEq]

variable {ι : Type*}

def whereAt : (ι × J ⊕ ι × J) ⊕ ι → ι × ℕ
  | .inl (.inl p) => (p.1,index J false p.2)
  | .inl (.inr p) => (p.1,index J true p.2)
  | .inr i => (i,0)

theorem injective : Function.Injective (whereAt (ι := ι) J) := by
  have hn (t : Bool) (j : J) : 0 ≠ index J t j := (index_ne J t j).symm
  rintro ((⟨a,j⟩ | ⟨a,j⟩) | a) ((⟨b,l⟩ | ⟨b,l⟩) | b) <;>
    simp [whereAt,index_iff,index_ne,hn]

variable {G : Type*} [Group G]

def letter (x : ι → G) (c : G) (t : Bool) (p : ι × J) :=
  reserve (x p.1) c (index J t p.2)

def next (x : ι → G) (c : G) (a : ι) := reserve (x a) c 0

variable {k A D : Type*} [Field k] [DivisionRing A] [DivisionRing D]
  [Algebra k A] [Algebra k D]

theorem free {i : A →ₐ[k] D} {x : ι → Dˣ} (h : FreeLetters i (fun l => (x l : D)))
    {c : Dˣ} (hc : (c : D) ∈ i.toRingHom.fieldRange) (ht : Transcendental k (c : D)) :
    RowFree i (fun p => (↑(letter J x c false p) : D)) (fun p => (↑(letter J x c true p) : D))
      (fun a => (↑(next x c a) : D)) := by
  unfold RowFree
  convert (h.unit_reserves hc ht).reindex (whereAt J) (injective J) using 1
  funext p
  rcases p with ((p | p) | p) <;> rfl

end Allocation

namespace Piece

variable {k : Type v} [Field k] {ι : Type w} {J : Type z} [Countable J]
  {M P B : Piece.{max u v w z} k}

/-- Each word family is assigned its own copy of the list. This is
important for `prop:posgen`, where the word v must stay fixed. -/
structure Batch (P : Piece.{u} k) (B : Piece.{v'} k) (ι J : Type*) [Countable J] where
  x : ι → P.Eˣ
  a : ι × J → B.Eˣ
  b : ι × J → B.Eˣ
  d : ι × J → B.E

namespace Batch

section General

variable {M P B : Piece.{u} k} (L : Batch P B ι J)

def rows : Rows P B (ι × J) :=
  ⟨Allocation.letter J L.x P.c false,Allocation.letter J L.x P.c true,L.a,L.b,L.d⟩

def fresh := Allocation.next L.x P.c

theorem free (e : M.Edge P) (ht : Transcendental k (P.c : P.E))
    (hf : FreeLetters e.right (fun j => (L.x j : P.E))) :
    L.rows.Free e L.fresh := by
  have hc : (P.c : P.E) ∈ e.right.toRingHom.fieldRange :=
    umap_range_iff.mpr ⟨_, e.right_square⟩
  exact Allocation.free J hf hc ht

end General

theorem realize (L : Batch P B ι J) (e : M.Edge P) (F : M.Arrow B)
    (ht : Transcendental k (P.c : P.E)) (hf : FreeLetters e.right (fun j => (L.x j : P.E)))
    (hc : L.rows.Covers F) :
    ∃ (Q : Piece.{max u v w z} k) (f : P.Edge Q) (g : B.Arrow Q),
      e.Compatible f (g.comp F) ∧ f.Generates ∧ L.rows.Solved f g ∧
      FreeLetters f.right (fun j => f.left (L.fresh j)) := by
  obtain ⟨Q,f,g,h,hg,hs,hw,_⟩ :=
    step.{u,v,max w z,w} e F L.rows L.fresh (L.free e ht hf) hc
  exact ⟨Q,f,g,h,hg,hs,hw⟩

end Batch

end Piece
end
end FreeCenter
