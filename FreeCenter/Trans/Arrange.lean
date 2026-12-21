module

public import FreeCenter.Trans.Table
public import FreeCenter.Intervals.Augment

/-! Arrange all valid row requests for `prop:trans` while keeping the
other rows and every unspent pair free (`aux:schedule`). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


theorem FreeLetters.rotate_three {k A D ι J κ : Type*} [Field k] [DivisionRing A] [DivisionRing D]
    [Algebra k A] [Algebra k D] {a : A →ₐ[k] D} {x : ι → D} {y : J → D} {z : κ → D}
    (h : FreeLetters a (Sum.elim x (Sum.elim y z))) :
    FreeLetters a (Sum.elim y (Sum.elim x z)) := by
  let e : J ⊕ ι ⊕ κ → ι ⊕ J ⊕ κ
    | .inl y => .inr (.inl y)
    | .inr (.inl x) => .inl x
    | .inr (.inr z) => .inr (.inr z)
  have he : Function.Injective e := by
    rintro (a | a | a) (b | b | b) <;> simp [e]
  convert h.reindex e he using 1
  funext p
  rcases p with (p | p | p) <;> rfl

namespace Trans

variable {k : Type v} [Field k] {ι : Type w} {X M P Q : Piece.{u} k} {n : ℕ}
    (z : Label → X.Eˣ)

/-- The joint reserve at an endpoint, before processing requests
at distance n+2. -/
def Tail (n : ℕ) {d : ℕ} (W : Window X P d) (i : M.E →ₐ[k] P.E) (x : ι → X.Eˣ) :=
  FreeLetters i (Sum.elim (fun j => W.pt 0 (x j))
    (fun p => W.pt 0 (pair (X := X) z n p)))

/-- Reflected reserve over the opposite endpoint. -/
def Back (n : ℕ) {d : ℕ} (W : Window X P d) (i : M.E →ₐ[k] P.E) :=
  FreeLetters i (fun p => P.θ (W.pt 0 (pair (X := X) z n p)))

variable {A : Window X M n} {L : Window X P (n+1)} {e : M.Edge P} {x : ι → X.Eˣ}
  [Countable M.E] {z}

/-- A distinct block of letters from the current stage for every
valid table, disjoint from all remaining stages. -/
theorem prepare (A : Window X M n) (h : Tail (X := X) (M := M) z n L e.right x) :
    FreeLetters e.right (Sum.elim (fun p : (Job z A × Bool) × ℕ =>
      letter z L p.1.1.val p.1.2 p.2)
      (Sum.elim (fun j => L.pt 0 (x j)) (fun p => L.pt 0 (pair (X := X) z (n+1) p)))) := by
  let a : ((Job z A × Bool) × ℕ) ⊕ ι ⊕ PairIndex → ι ⊕ PairIndex
    | .inl ((t,b),j) => .inr ((0,t.val.number,b,j),false)
    | .inr (.inl i) => .inl i
    | .inr (.inr p) => .inr ((p.1.1+1,p.1.2),p.2)
  have ha : Function.Injective a := by
    rintro (⟨⟨t,b⟩,j⟩ | i | ⟨⟨d,r⟩,c⟩) (⟨⟨t',b'⟩,j'⟩ | i' | ⟨⟨d',r'⟩,c'⟩) <;>
      simp [a,Table.number_injective.eq_iff,Subtype.val_inj]
    exact fun h h' h'' => ⟨⟨h,h'⟩,h''⟩
  unfold Tail at h
  convert h.reindex a ha using 1
  funext p
  rcases p with ⟨⟨t,b⟩,j⟩ | i | p
  · rfl
  · rfl
  · simp only [pair_succ, Function.comp_apply, a, Sum.elim_inr]

theorem outputs (A : Window X M n) (h : Tail (X := X) (M := M) z n L e.right x) :
    FreeLetters e.right (Sum.elim (fun j => L.pt 0 (x j))
      (Sum.elim (Sum.elim (fun p : Index z A => output z A L e p.1.val false p.2)
        (fun p : Index z A => output z A L e p.1.val true p.2))
        (fun p => L.pt 0 (pair (X := X) z (n+1) p)))) :=
  (output_free (L := L) (A := A) (prepare A h)).rotate_three

def rows (A : Window X M n) (h : Tail (X := X) (M := M) z n L e.right x) :
    Piece.Rows P M (Index z A) where
  l p := Units.mk0 _ ((outputs A h).distinct.2 (.inr (.inl (.inl p))))
  h p := Units.mk0 _ ((outputs A h).distinct.2 (.inr (.inl (.inr p))))
  a p := p.1.val.a p.2
  b p := p.1.val.b p.2
  d p := p.1.val.d p.2

theorem served {h : Tail (X := X) (M := M) z n L e.right x}
    {f : P.Edge Q} {g : M.Arrow Q} (hs : (rows A h).Solved f g) : Done z A L e f g :=
  fun t ht j => hs ⟨⟨t,ht⟩,j⟩


section Step

variable {X M P B : Piece.{max u v w} k} {A : Window X M n} {L : Window X P (n+1)}
    {e : M.Edge P} {x : ι → X.Eˣ} {z : Label → X.Eˣ} [Countable M.E]
    [Countable B.E] [Nonempty ι]

theorem step (he : A.Faces L e) (F : M.Arrow B)
    (ht : Transcendental k (P.c : P.E)) (h : Tail (X := X) (M := M) z n L e.right x)
    {H : ι → Subgroup X.Eˣ} (hc : ∀ j, X.c ∈ H j) (hx : ∀ j, x j ∈ H j) :
    ∃ (Q : Piece.{max u v w} k) (f : P.Edge Q) (g : B.Arrow Q) (Z : Window X Q (n+2)),
      L.Faces Z f ∧ e.Compatible f (g.comp F) ∧ f.Generates ∧
      Piece.Solves Z (g.comp F) H ∧ Done z A L e f (g.comp F) ∧
      Tail (X := X) (M := P) z (n+1) Z f.right (Allocation.next x X.c) ∧
      Back (X := X) (M := P) z (n+1) Z f.left ∧
      ∀ j, Allocation.next x X.c j ∈ H j := by
  obtain ⟨Q,f,g,Z,hZ,hg,hf,hs,hr,htail,hback,hnext⟩ :=
    Difference.augment.{u,v,w,max u v w,0} he F (rows A h) (pair (X := X) z (n+1))
      ht (outputs A h) hc hx
  exact ⟨Q,f,g,Z,hZ,hg,hf,hs,served hr,htail,hback,hnext⟩

end Step

end Trans
end
end FreeCenter
