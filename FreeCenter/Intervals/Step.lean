module

public import FreeCenter.Intervals.Edge
public import FreeCenter.Intervals.Reserve

/-! The induction step of `con:segments`, including `aux:reserve`
and arbitrary extra graded coefficients from rows in `aux:schedule`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

namespace Piece

variable {k : Type v} [Field k] {A : Piece.{u} k} {P : Piece.{w} k} {Q : Piece.{z} k}

theorem Edge.generated_of_image (e : P.Edge Q) {D : Type*} [DivisionRing D] [Algebra k D]
    (i : Q.E →ₐ[k] D) (s : Dˣ) (he : ∀ a, i (Q.θ a) = ad s (i a))
    (hg : i.toRingHom.fieldRange =
      generated k (Set.range (i.comp e.left) ∪ Set.range (ad s ∘ (i.comp e.left)))) :
    e.Generates := by
  let S := Subfield.closure (Set.range e.left ∪ Set.range e.right)
  have hl (a) : i (e.left a) ∈ S.map i.toRingHom :=
    ⟨_, Subfield.subset_closure (Or.inl ⟨a,rfl⟩),rfl⟩
  have hh : i.toRingHom.fieldRange ≤ S.map i.toRingHom := by
    rw [hg,generated_le]
    constructor
    · intro a
      rw [← (i.comp e.left).commutes]
      exact hl _
    · rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩)
      · exact hl _
      · change ad s (i (e.left a)) ∈ _
        rw [← he,e.theta_left]
        exact ⟨_,Subfield.subset_closure (Or.inr ⟨_,rfl⟩),rfl⟩
  apply top_unique
  intro a _
  obtain ⟨b,hb,he⟩ := hh (range_self i a)
  exact i.toRingHom.injective he ▸ hb

section Rows

variable {ι : Type*}

/-- The two free inputs of each row are in the left window. Its three
coefficients are in the chosen graded extension of the middle. -/
structure Rows (P : Piece.{u} k) (B : Piece.{w} k) (ι : Type*) where
  l : ι → P.Eˣ
  h : ι → P.Eˣ
  a : ι → B.Eˣ
  b : ι → B.Eˣ
  d : ι → B.E

namespace Rows

variable {B : Piece.{u} k} (L : Rows P B ι)

def Free (e : A.Edge P) {κ : Type*} (W : κ → P.Eˣ) : Prop :=
  RowFree e.right (fun j => (L.l j : P.E)) (fun j => (L.h j : P.E)) (fun j => (W j : P.E))

def Solved (f : P.Edge Q) (g : B.Arrow Q) : Prop :=
  ∀ j, Q.θ (f.left (L.h j)) =
    g.e (L.a j) * f.left (L.l j) * g.e (L.b j) + g.e (L.d j)

def Covers {M : Piece.{z} k} (F : Arrow M B) : Prop :=
  ∀ x : B.Eˣ, (x : B.E) ∈ F.e.toRingHom.fieldRange ∨
    ∃ j, L.a j = 1 ∧ L.b j = x ∧ L.d j = 0

theorem Solved.unit {L : Rows P B ι} {f : P.Edge Q} {g : B.Arrow Q}
    (h : L.Solved f g) (j : ι) (hd : L.d j = 0) :
    Q.reflect (umap f.left (L.h j)) =
      umap g.e (L.a j) * umap f.left (L.l j) * umap g.e (L.b j) := by
  have he := h j
  rw [hd,map_zero,add_zero] at he
  exact Units.ext he

end Rows
end Rows

section Step

variable {ι : Type w} {κ : Type z} {M P B : Piece.{max u v w z} k}

/-- One step of the interval induction. The conclusion uses the exact
generated even field, even when the ambient reflection was built with
an enlarged graded middle. -/
theorem step (e : M.Edge P) (F : M.Arrow B) (L : Rows P B ι) (W : κ → P.Eˣ)
    (hw : L.Free e W) (hc : L.Covers F) :
    ∃ (Q : Piece.{max u v w z} k) (f : P.Edge Q) (g : B.Arrow Q),
      e.Compatible f (g.comp F) ∧ f.Generates ∧ L.Solved f g ∧
      FreeLetters f.right (fun j => f.left (W j)) ∧
      FreeLetters f.left (fun j => Q.θ (f.left (W j))) := by
  have hc' : (B.inc.comp F.e) M.c = (B.s : B.D) * B.s := by
    rw [AlgHom.comp_apply,← umap_val,F.square,B.square]
  obtain ⟨D,_,_,G,I,J,H⟩ := reflect_rows B.scalars (B.inc.comp F.e)
    (fun _ => B.isEven _) e.right B.s B.odd hc' hw
    (fun j => umap B.inc (L.a j)) (fun j => umap B.inc (L.b j))
    (fun j => B.inc (L.d j)) (fun _ => B.isEven _) (fun _ => B.isEven _) (fun _ => B.isEven _)
  let t := umap I B.s
  obtain ⟨hI,hJ,hIJ,rows,hw₁,hw₂⟩ := H
  have hij (x : M.E) : I (B.inc (F.e x)) = J (e.right x) := DFunLike.congr_fun hIJ x
  have hs : G.Odd t := hI.odd B.odd
  have hjc : umap J P.c = t^2 := by
    apply Units.ext
    rw [umap_val,← e.right_square,umap_val,← hij,← umap_val,F.square,B.square,map_mul,pow_two]
    rfl
  let X := Set.range J ∪ Set.range (ad t ∘ J)
  let i := generatedMap k X
  have hr : i.toRingHom.fieldRange = generated k X := Subfield.fieldRange_subtype _
  have ht : StableEven G t i.toRingHom.fieldRange := by
    rw [hr]
    apply stable_generated hs J hJ
    have hu := congrArg Units.val hjc
    rw [umap_val,pow_two,Units.val_mul] at hu
    exact RingHom.mem_fieldRange.mpr ⟨_,hu⟩
  let Q := ht.cut
  have hl (x) : J x ∈ i.toRingHom.fieldRange := hr.symm ▸ subset_generated k X (Or.inl ⟨x,rfl⟩)
  have hB (x) : I (B.inc x) ∈ i.toRingHom.fieldRange := by
    by_cases hz : x = 0
    · rw [hz,map_zero,map_zero]; exact zero_mem _
    rcases hc (Units.mk0 x hz) with hx | ⟨j,ha,hb,hd⟩
    · obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp hx
      change F.e a = x at ha
      rw [← ha,hij]
      exact hl _
    · have hrow : ad t (J (L.h j)) =
          I (B.inc (L.a j)) * J (L.l j) * I (B.inc (L.b j)) + I (B.inc (L.d j)) := rows j
      rw [ha,hb,hd,Units.val_one,Units.val_mk0,map_one,map_one,one_mul,map_zero,map_zero,
        add_zero] at hrow
      have hh : ad t (J (L.h j)) ∈ i.toRingHom.fieldRange :=
        hr.symm ▸ subset_generated k X (Or.inr ⟨_,rfl⟩)
      have := mul_mem (inv_mem (hl (L.l j))) hh
      rwa [hrow, inv_mul_cancel_left₀ ((map_ne_zero_iff J J.toRingHom.injective).mpr
        (L.l j).ne_zero)] at this
  obtain ⟨g,_,hg⟩ := ht.factor I rfl hB
  obtain ⟨l,hl'⟩ := factor_alg i J hl
  have hil (x) : i (l x) = J x := DFunLike.congr_fun hl' x
  have hig (x) : i (g.e x) = I (B.inc x) := DFunLike.congr_fun hg x
  let f : P.Edge Q := ⟨l, umap_injective i (by rw [← umap_comp,hl',hjc,ht.embed_square])⟩
  have hr' : i.comp f.right = ((adAlg k t).comp J).comp P.θ.symm.toAlgHom := by
    apply AlgHom.ext
    intro a
    change i (ht.cut.θ (l (P.θ.symm a))) = ad t (J (P.θ.symm a))
    rw [ht.embed_theta,hil]
  refine ⟨Q,f,g,?_,?_,?_,?_,?_⟩
  · intro a
    exact i.toRingHom.injective ((hil _).trans ((hij a).symm.trans (hig _).symm))
  · apply f.generated_of_image i t ht.embed_theta
    change i.toRingHom.fieldRange = generated k (Set.range (i.comp l) ∪ Set.range (ad t ∘ (i.comp l)))
    rw [hl']
    exact hr
  · intro j
    apply i.toRingHom.injective
    change i (ht.cut.θ (l (L.h j))) =
      i (g.e (L.a j) * l (L.l j) * g.e (L.b j) + g.e (L.d j))
    rw [ht.embed_theta, map_add,map_mul,map_mul,hig,hig,hig,hil,hil]
    exact rows j
  · rw [← freeLetters_map_iff i,hr']
    have hv : i ∘ (fun j => f.left (W j)) = J ∘ (fun j => (W j : P.E)) := funext fun _ => hil _
    rw [hv]
    exact hw₂.mono P.θ.symm.toAlgHom
  · rw [← freeLetters_map_iff i]
    change FreeLetters (i.comp l) (i ∘ (fun j => ht.cut.θ (l (W j))))
    rw [hl']
    simp only [Function.comp_def,ht.embed_theta,hil]
    exact hw₁

end Step

end Piece
end
end FreeCenter
