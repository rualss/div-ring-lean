module

public import FreeCenter.Intervals.Step

/-! The first prescribed row in `lem:relations` (lines 671–680). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

/-- Empty interval, point, and the inputs proved in `lem:params`.
The construction of this data is in Initial.Base. -/
structure Start (k : Type v) [Field k] (ι : Type w) where
  M : Piece.{u} k
  P : Piece.{u} k
  F : M.Arrow P
  r : ι → M.Eˣ
  U : ι → P.Eˣ
  trans : Transcendental k (M.c : M.E)
  free : FreeLetters F.e (fun p : ι × Bool =>
    if p.2 then (P.inverse (U p.1) : P.E) else (U p.1 : P.E))

namespace Start

variable {k : Type v} [Field k] {ι : Type w} (S : Start.{u,v,w} k ι)

def a (j : ι) := S.r j * (S.M.reflect (S.r j))⁻¹
def β (j : ι) := MulAut.conj (S.r j) S.M.c

theorem trans_beta (j : ι) : Transcendental k (S.β j : S.M.E) :=
  (transcendental_map_iff (adAlg k (S.r j))).mpr S.trans

def l (j : ι) := (S.U j ^ 2 * S.P.c)⁻¹
def h (j : ι) := S.P.inverse (umap S.F.e (S.a j * S.M.c) * S.U j *
  umap S.F.e (S.M.reflect (S.a j) * S.M.c))
def w (j : ι) := S.U j * umap S.F.e (S.β j) * S.U j

def rows : Piece.Rows S.P S.M ι :=
  ⟨S.l,S.h,fun _ => 1, fun _ => 1, fun _ => 0⟩

theorem first_pair : FreeLetters S.F.e (Sum.elim (fun j => (S.U j : S.P.E))
    (fun j => (S.P.inverse (S.U j) : S.P.E))) := by
  let e : ι ⊕ ι → ι × Bool := Sum.elim (fun j => (j,false)) (fun j => (j,true))
  have he : Function.Injective e := by
    rintro (a | a) (b | b) <;> simp [e]
  convert S.free.reindex e he using 1
  funext p
  cases p <;> rfl

theorem inputs : FreeLetters S.F.e (Sum.elim
    (Sum.elim (fun j => ((S.U j : S.P.E)^2)) (fun j => (S.P.inverse (S.U j) : S.P.E)))
    (fun j => (S.w j : S.P.E))) := by
  have ht := S.first_pair.split_left (fun j => S.F.e (S.β j))
    (fun _ => range_self _ _) (fun j => (transcendental_map_iff _).mpr (S.trans_beta j))
  let e : (ι ⊕ ι) ⊕ ι → ι × Bool ⊕ ι
    | .inl (.inl j) => .inl (j,false)
    | .inl (.inr j) => .inr j
    | .inr j => .inl (j,true)
  have he : Function.Injective e := by
    rintro ((a | a) | a) ((b | b) | b) <;> simp [e]
  convert ht.reindex e he using 1
  funext p
  rcases p with ((j | j) | j) <;> rfl

theorem row_free : S.rows.Free S.F.edge S.w := by
  let a' : (ι ⊕ ι) ⊕ ι → S.M.Eˣ
    | .inl (.inr j) => S.M.inverse (S.a j * S.M.c)
    | _ => 1
  let b' : (ι ⊕ ι) ⊕ ι → S.M.Eˣ
    | .inl (.inl _) => S.M.c
    | .inl (.inr j) => S.M.inverse (S.M.reflect (S.a j) * S.M.c)
    | _ => 1
  let t : (ι ⊕ ι) ⊕ ι → Bool
    | .inl (.inl _) => true
    | _ => false
  have hf := (S.inputs.scales (fun j => umap S.F.e (a' j)) (fun j => umap S.F.e (b' j))
    (fun _ => range_self _ _) (fun _ => range_self _ _)).invert_some t
  have eq : S.F.edge.right = S.F.e := AlgHom.ext S.F.right_eq
  rw [Piece.Rows.Free,eq,RowFree]
  convert hf using 1
  funext p
  rcases p with ((j | j) | j)
  · simp only [rows,l,Sum.elim_inl, t,a',b',map_one,Units.val_one,one_mul,S.F.square,
      Units.val_inv_eq_inv_val,Units.val_mul,Units.val_pow_eq_pow_val,↓reduceIte]
  · simp only [rows,h,Sum.elim_inl, Sum.elim_inr, t,a',b',map_mul,S.F.inverse,
      Units.val_mul,↓reduceIte,Bool.false_eq_true]
  · simp only [Sum.elim_inr,t,a',b',map_one,Units.val_one,one_mul,mul_one,
      ↓reduceIte,Bool.false_eq_true]

theorem positive {Q : Piece.{z} k} (f : S.P.Edge Q) (g : S.M.Arrow Q)
    (hc : S.F.edge.Compatible f g) (hs : S.rows.Solved f g) (j : ι) :
    umap f.left (S.U j) ^ 2 * Q.c * umap g.e (S.a j * S.M.c) *
      umap f.right (S.U j) * umap g.e (S.M.reflect (S.a j) * S.M.c) = 1 := by
  have hr' (a) : umap f.right (umap S.F.e a) = umap g.e a := Units.ext (hc.other _)
  have he := hs.unit j rfl
  change Q.reflect (umap f.left (S.h j)) = umap g.e 1 * umap f.left (S.l j) * umap g.e 1 at he
  rw [f.reflect_left,h,S.P.reflect_inverse,map_mul,map_mul,hr',hr',map_one,one_mul,
    mul_one,l,map_inv,map_mul (umap f.left),map_pow,f.square] at he
  rw [mul_assoc (_ ^ 2 * Q.c), mul_assoc (_ ^ 2 * Q.c), he, mul_inv_cancel]


/-- First application of the interval step, including the reserve
at the left endpoint over the entire right point. -/
theorem first (S : Start.{max u v w,v,w} k ι) :
    ∃ (Q : Piece.{max u v w} k) (f : S.P.Edge Q) (g : S.M.Arrow Q),
      S.F.edge.Compatible f g ∧ f.Generates ∧
      (∀ j, umap f.left (S.U j) ^ 2 * Q.c * umap g.e (S.a j * S.M.c) *
        umap f.right (S.U j) * umap g.e (S.M.reflect (S.a j) * S.M.c) = 1) ∧
      FreeLetters f.right (fun j => f.left (S.w j)) := by
  obtain ⟨Q,f,g,hc,hg,hs,hw,_⟩ := Piece.step.{u,v,w,w} S.F.edge (Piece.Arrow.id _)
    S.rows S.w S.row_free (fun x => Or.inl (RingHom.mem_fieldRange.mpr ⟨x,rfl⟩))
  exact ⟨Q,f,g,hc,hg,S.positive _ _ hc hs,hw⟩

/-- Extending the point before the first step keeps all initial data
and the joint freeness needed by the first row. -/
abbrev extend {T : Piece.{u} k} (f : S.P.Arrow T) : Start.{u,v,w} k ι where
  M := S.M
  P := T
  F := f.comp S.F
  r := S.r
  U j := umap f.e (S.U j)
  trans := S.trans
  free := by
    convert (freeLetters_map_iff f.e _ _).mpr S.free using 1
    · rfl
    funext p
    rcases p with ⟨j,_ | _⟩
    · rfl
    · exact congrArg Units.val (f.inverse (S.U j)).symm

end Start
end
end FreeCenter
