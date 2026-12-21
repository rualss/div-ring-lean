module

public import FreeCenter.Trans.Arrange

/-! Adjoin countably many even letters together with their reflected
partners for `prop:trans`, lines 1399–1403. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


namespace Trans

variable {k : Type v} [Field k] {P Q : Piece.{u} k}

theorem reflected_pairs (f : P.Arrow Q) (z : Label → Q.Eˣ)
    (h : FreeLetters f.d (fun j => Q.inc (z j))) :
    FreeLetters f.e (fun p => (pair (X := Q) z 0 p : Q.E)) := by
  let x : Empty → Q.D := Empty.elim
  let y (j) := Q.inc (z j)
  let a : Empty → P.Dˣ := Empty.elim
  have hh : FreeLetters f.d (Sum.elim x y) := by
    let r : Empty ⊕ Label → Label := Sum.elim Empty.elim id
    have hr : Function.Injective r := by
      rintro (_ | b) (_ | d) h <;> first | contradiction | exact congrArg Sum.inr h
    convert h.reindex r hr using 1
    funext j
    rcases j with j | j
    · exact j.elim
    · rfl
  have ht := free_row_family P.scalars P.inc P.isEven P.odd a a (fun _ => 0)
    (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) f.d x y hh
  let e (p : PairIndex) : ((Empty ⊕ Empty) ⊕ Label) ⊕ Label :=
    if p.2 then .inr p.1 else .inl (.inr p.1)
  have he : Function.Injective e := by
    rintro ⟨i,_ | _⟩ ⟨j,_ | _⟩ <;> simp [e]
  rw [← freeLetters_map_iff Q.inc,show Q.inc.comp f.e = f.d.comp P.inc from
    AlgHom.ext fun x => (f.inc x).symm]
  convert ht.reindex e he using 1
  funext p
  rcases p with ⟨⟨d,r⟩,_ | _⟩
  · simp only [Function.comp_apply,pair,Nat.zero_add, Bool.false_eq_true,↓reduceIte]
    rfl
  · simp only [Function.comp_apply,pair,Nat.zero_add,↓reduceIte,Q.reflect_val,Q.inc_theta]
    change ad Q.s _ = ad (umap f.d P.s) _
    rw [f.odd]

/-- All future pairs can be adjoined at the initial point. Subsequent
steps will only use the endpoints, with the remaining pairs included
in the reserve on both sides. -/
theorem point_extension (P : Piece.{max u v} k) [Countable P.E] :
    ∃ (Q : Piece.{max u v} k) (_ : Countable Q.E) (f : P.Arrow Q) (z : Label → Q.Eˣ),
      FreeLetters f.d (fun j => Q.inc (z j)) ∧
      FreeLetters f.e (fun p => (pair (X := Q) z 0 p : Q.E)) := by
  let i := freeCoeff k P.D Label
  let w := freeVar k P.D Label
  obtain ⟨G,hi,hw⟩ := Grading.free_even P.G P.scalars Label
  have hk (a : k) : G.Even (algebraMap k _ a) := by
    rw [← i.commutes]; exact hi.even (P.scalars a)
  let Q := Piece.full G hk (umap i P.s) (hi.odd P.odd)
  have : Countable P.D := P.countableD
  have : Countable Q.D := inferInstanceAs (Countable (FreeField k P.D Label))
  obtain ⟨f,hf⟩ := Piece.Arrow.of_graded (P := P) (Q := Q) i hi rfl
  let x (j : Label) := Units.mk0 _ ((freeVar_free k P.D Label).distinct.2 j)
  choose z hz using fun j => Q.unit_pull (x := x j) (hw j)
  have h : FreeLetters f.d (fun j => Q.inc (z j)) := by
    have he : (fun j => Q.inc (z j)) = w := funext fun j => congrArg Units.val (hz j)
    rw [hf,he]
    exact freeVar_free _ _ _
  exact ⟨Q,Q.countableE,f,z,h,reflected_pairs f z h⟩

end Trans

namespace Start

open FreeCenter.Trans

variable {k : Type v} [Field k] {ι : Type w} (S : Start.{u,v,w} k ι)

def Fresh (z : Label → S.P.Eˣ) : Prop :=
  S.rows.Free S.F.edge (Sum.elim S.w (pair (X := S.P) z 0))

theorem fresh_extend {Q : Piece.{u} k} (f : S.P.Arrow Q) (z : Label → Q.Eˣ)
    (hz : FreeLetters f.e (fun p => (pair (X := Q) z 0 p : Q.E))) :
    (S.extend f).Fresh z := by
  have he : (S.extend f).F.edge.right = f.e.comp S.F.edge.right := by
    apply AlgHom.ext
    intro x
    rw [Piece.Arrow.right_eq,AlgHom.comp_apply,Piece.Arrow.right_eq]
    rfl
  have hj := FreeLetters.join S.row_free hz
  let m : (ι ⊕ ι) ⊕ ι ⊕ PairIndex → ((ι ⊕ ι) ⊕ ι) ⊕ PairIndex
    | .inl p => .inl (.inl p)
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr p) => .inr p
  have hm : Function.Injective m := by
    rintro (a | a | a) (b | b | b) <;> simp [m]
  rw [Fresh,Piece.Rows.Free,RowFree,he]
  convert hj.reindex m hm using 1
  funext p
  have hl (j) : (S.extend f).l j = umap f.e (S.l j) := by
    change (umap f.e (S.U j) ^ 2 * Q.c)⁻¹ = umap f.e _
    rw [l,map_inv,map_mul,map_pow,f.square]
  have hh (j) : (S.extend f).h j = umap f.e (S.h j) := by
    rw [h, h, f.inverse,map_mul (umap f.e),map_mul (umap f.e)]
    rfl
  have hw (j) : (S.extend f).w j = umap f.e (S.w j) := by
    rw [w,w,map_mul (umap f.e),map_mul (umap f.e)]
    rfl
  rcases p with (j | j) | j | j
  · exact congrArg Units.val (hl j)
  · exact congrArg Units.val (hh j)
  · exact congrArg Units.val (hw j)
  · rfl

end Start
end
end FreeCenter
