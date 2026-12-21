module

public import FreeCenter.Trans.Prefixes
public import FreeCenter.Intervals.Descent

/-! A countable list of row formulas sufficient for the extra
requirements in `aux:schedule` and `prop:trans`. Terms may involve
the translated and reflected fresh letters of the middle. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


namespace Trans

/-- Side of the equation, number of the letter, point of the middle,
and whether the letter is reflected. -/
abbrev Input := Bool × ℕ × ℕ × Bool

/-- A request for two affine families of n entries, each with m
prefixes. The last three fields specify the ordinary reflection rows. -/
structure Table (D : Type*) [DivisionRing D] where
  m : ℕ
  n : ℕ
  matrix : Bool → Fin m → Fin n → Term D Input
  offset : Bool → Fin n → Term D Input
  a : Fin n → Dˣ
  b : Fin n → Dˣ
  d : Fin n → D

namespace Table

variable {D : Type*} [DivisionRing D] [Countable D]

set_option synthInstance.maxSize 512 in
instance : Countable (Table D) := by
  let f (t : Table D) : Σ m n : ℕ, (Bool → Fin m → Fin n → Term D Input) ×
      (Bool → Fin n → Term D Input) × (Fin n → Dˣ) × (Fin n → Dˣ) × (Fin n → D) :=
    ⟨t.m,t.n,t.matrix,t.offset,t.a,t.b,t.d⟩
  apply Function.Injective.countable (f := f)
  rintro ⟨m,n,l,a,b,c,d⟩ ⟨m',n',l',a',b',c',d'⟩ h
  cases h
  rfl

def number := (Countable.exists_injective_nat (Table D)).choose

theorem number_injective : Function.Injective (number (D := D)) :=
  (Countable.exists_injective_nat (Table D)).choose_spec

end Table

/-- The first coordinate is the stage of use. All larger numbers
remain free. The next is the index of the formula. -/
abbrev Label := ℕ × ℕ × Bool × ℕ
abbrev PairIndex := Label × Bool

variable {k : Type v} [Field k] {X M P B Q : Piece.{u} k} {n : ℕ}
    (z : Label → X.Eˣ)

/-- The additional pair of even letters w,w' of line 1401. -/
def pair (n : ℕ) (p : PairIndex) : X.Eˣ :=
  let x := z (n+p.1.1,p.1.2)
  if p.2 then X.reflect x else x

theorem pair_succ (n : ℕ) (p : PairIndex) :
    pair (X := X) z (n+1) p = pair (X := X) z n ((p.1.1+1,p.1.2),p.2) := by
  unfold pair
  rw [show n+1+p.1.1 = n+(p.1.1+1) by omega]

variable (A : Window X M n) (L : Window X P (n+1)) [Countable M.E]

def variableAt (t : Table M.E) (p : Input) : M.E :=
  A.pt p.2.2.1 (pair (X := X) z n ((0,t.number,p.1,p.2.1),p.2.2.2))

def coeff (t : Table M.E) (b : Bool) (l : Fin t.m) (j : Fin t.n) : M.E :=
  Term.eval (RingHom.id _) (variableAt z A t) (t.matrix b l j)

def offset (t : Table M.E) (b : Bool) (j : Fin t.n) : M.E :=
  Term.eval (RingHom.id _) (variableAt z A t) (t.offset b j)

/-- An assignment can be made whenever the two resulting systems of
rows span, with no validity test on formulas other than this rank. -/
def Valid (t : Table M.E) : Prop := ∀ b, RowSurjective (coeff z A t b)

abbrev Job := {t : Table M.E // Valid z A t}
abbrev Index := Σ t : Job z A, Fin t.val.n

def letter (t : Table M.E) (b : Bool) (j : ℕ) : P.E :=
  L.pt 0 (z (n,t.number,b,j))

def output (e : M.Edge P) (t : Table M.E) (b : Bool) (j : Fin t.n) : P.E :=
  e.right (offset z A t b j) + ∑ l : Fin t.m,
    prefixProd (letter z L t b) (l.val+1) * e.right (coeff z A t b l j)

/-- The schedule for a new edge. The formula can depend on its own
fresh letters in the middle, and the conclusion uses the exact values
of each prefix in the old left interval. -/
def Done (e : M.Edge P) (f : P.Edge Q) (g : M.Arrow Q) : Prop :=
  ∀ t, Valid z A t → ∀ j,
    Q.θ (f.left (output z A L e t true j)) =
      g.e (t.a j) * f.left (output z A L e t false j) * g.e (t.b j) + g.e (t.d j)

variable {A L z}

theorem output_free {e : M.Edge P} {κ : Type*} {y : κ → P.E}
    (hx : FreeLetters e.right (Sum.elim (fun p : (Job z A × Bool) × ℕ =>
      letter z L p.1.1.val p.1.2 p.2) y)) :
    FreeLetters e.right (Sum.elim
      (Sum.elim (fun p : Index z A => output z A L e p.1.val false p.2)
        (fun p : Index z A => output z A L e p.1.val true p.2)) y) := by
  let m := fun a : Job z A × Bool => a.1.val.m
  let d := fun a : Job z A × Bool => a.1.val.n
  have hh := FreeLetters.prefix_rows (ι := Job z A × Bool) (a := e.right)
    (x := fun a => letter z L a.1.val a.2) (m := m) (n := d) hx
    (fun p => coeff z A p.1.val p.2) (fun p => offset z A p.1.val p.2)
    (fun p => p.1.prop p.2)
  let r : (Index z A ⊕ Index z A) ⊕ κ → (Σ p, Fin (d p)) ⊕ κ
    | .inl (.inl p) => .inl ⟨(p.1,false),p.2⟩
    | .inl (.inr p) => .inl ⟨(p.1,true),p.2⟩
    | .inr p => .inr p
  let s : (Σ p, Fin (d p)) ⊕ κ → (Index z A ⊕ Index z A) ⊕ κ
    | .inl ⟨(p,false),j⟩ => .inl (.inl ⟨p,j⟩)
    | .inl ⟨(p,true),j⟩ => .inl (.inr ⟨p,j⟩)
    | .inr p => .inr p
  have hr : Function.LeftInverse s r := by rintro ((p | p) | p) <;> rfl
  convert hh.reindex r hr.injective using 1
  funext p
  rcases p with ((p | p) | p) <;> rfl

end Trans
end
end FreeCenter
