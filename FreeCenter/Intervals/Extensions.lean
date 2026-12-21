module

public import FreeCenter.Intervals.Union

/-! Countable graded extensions over a fixed middle in `aux:schedule`.
They are combined by actual graded amalgamation and a direct limit. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


namespace Piece

variable {k : Type v} [Field k] {P : Piece.{u} k}

/-- Keep the extension countable while adjoining a whole list of values,
including mixed-parity entries. -/
theorem countable_part [Countable P.E] {W : Type u} [DivisionRing W]
    {H : Grading W} (i : P.D →+* W) (hi : CentralOver k i) (hg : P.G.Preserves H i)
    {ι : Type*} [Countable ι] (x : ι → W) :
    ∃ (Q : Piece.{u} k) (_ : Countable Q.E) (f : P.Arrow Q) (j : Q.D →+* W) (y : ι → Q.D),
      j.comp f.d.toRingHom = i ∧ j ∘ y = x ∧ Q.G.Preserves H j := by
  let z := Sum.elim x (H.proj ∘ x)
  let A := Subfield.closure (Set.range i ∪ Set.range z)
  have : Countable P.D := P.countableD
  have hc : Countable A := countable_closure ((Set.countable_range i).union (Set.countable_range z))
  let a := i.codRestrict A (fun r => Subfield.subset_closure (Or.inl ⟨r,rfl⟩))
  let j := A.subtype
  have hm (r : A) : H.proj (j r) ∈ j.fieldRange := by
    rw [show j.fieldRange = A from Subfield.fieldRange_subtype _]
    apply H.proj_mem_closure _ r.prop
    rintro _ (⟨b,rfl⟩ | ⟨l | l,rfl⟩)
    · rw [hg]
      exact Subfield.subset_closure (Or.inl ⟨_,rfl⟩)
    · exact Subfield.subset_closure (Or.inr ⟨Sum.inr l,rfl⟩)
    · change H.proj (H.proj (x l)) ∈ A
      rw [H.idem]
      exact Subfield.subset_closure (Or.inr ⟨Sum.inr l,rfl⟩)
  obtain ⟨G,hG⟩ := H.restrict j hm
  have ha : CentralOver k a := fun c r => Subtype.ext (hi c r)
  have hga : P.G.Preserves G a := fun b =>
    j.injective ((hG (a b)).symm.trans (hg b))
  obtain ⟨_,b,hb⟩ := ha.asAlgebra
  have hk (c : k) : G.Even (algebraMap k A c) := by
    rw [← b.commutes]
    exact (show P.G.Preserves G b.toRingHom from hb.symm ▸ hga).even (P.scalars _)
  have hb' : P.G.Preserves G b.toRingHom := hb.symm ▸ hga
  let Q := full G hk (umap b P.s) (hb'.odd P.odd)
  obtain ⟨f,hf⟩ := Arrow.of_graded (P := P) (Q := Q) b hb' rfl
  have : Countable Q.D := hc
  refine ⟨Q,Q.countableE,f,j,(fun l => ⟨x l,Subfield.subset_closure (Or.inr
    ⟨Sum.inl l,rfl⟩)⟩),?_,rfl,hG⟩
  rw [hf,hb]
  rfl

structure Ext (P : Piece.{u} k) where
  Q : Piece.{u} k
  [countable : Countable Q.E]
  i : P.Arrow Q

attribute [instance] Ext.countable

namespace Ext

def base (P : Piece.{u} k) [Countable P.E] : Ext P := ⟨P,Arrow.id P⟩

def Fits (R S : Ext P) : Prop :=
  ∃ f : R.Q.Arrow S.Q, ∀ x, f.d (R.i.d x) = S.i.d x

theorem Fits.refl (R : Ext P) : R.Fits R := ⟨Arrow.id _, fun _ => rfl⟩

theorem Fits.trans {R S T : Ext P} (h : R.Fits S) (h' : S.Fits T) : R.Fits T := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  exact ⟨g.comp f,fun a => (congrArg g.d (hf a)).trans (hg a)⟩

/-- Two countable extensions embed in a common countable extension
over the original graded ring. -/
theorem joint (R S : Ext P) : ∃ T, R.Fits T ∧ S.Fits T := by
  have : Countable R.Q.D := R.Q.countableD
  have : Countable S.Q.D := S.Q.countableD
  obtain ⟨W,_,_,G,f,g,hf,hg,he,ht⟩ := Amalgam.graded_amalgamate R.i.d S.i.d R.i.graded S.i.graded
  have : Countable W := countable_generated ((Set.countable_range f).union (Set.countable_range g)) ht
  have hk (a : k) : G.Even (algebraMap k W a) := by
    rw [← f.commutes]
    exact hf.even (R.Q.scalars a)
  let Q := full G hk (umap f R.Q.s) (hf.odd R.Q.odd)
  have : Countable Q.D := inferInstanceAs (Countable W)
  have hs : umap g S.Q.s = umap f R.Q.s := by
    rw [← S.i.odd,← R.i.odd,← umap_comp,← umap_comp,he]
  obtain ⟨a,ha⟩ := Arrow.of_graded (P := R.Q) (Q := Q) f hf rfl
  obtain ⟨b,hb⟩ := Arrow.of_graded (P := S.Q) (Q := Q) g hg hs
  let _ := Q.countableE
  refine ⟨⟨Q,a.comp R.i⟩,⟨a,fun _ => rfl⟩,b,fun x => ?_⟩
  change b.d (S.i.d x) = a.d (R.i.d x)
  rw [ha,hb]
  exact DFunLike.congr_fun he.symm x

theorem sequence (q : ℕ → Ext P) : ∃ T, ∀ n, (q n).Fits T := by
  let r : ℕ → Ext P := Nat.rec (q 0) fun n R => (joint R (q n)).choose
  have h (n) : (r n).Fits (r (n+1)) ∧ (q n).Fits (r (n+1)) :=
    (joint (r n) (q n)).choose_spec
  choose f hf using fun n => (h n).1
  obtain ⟨C⟩ := union_exists (fun n => (r n).Q) f
  let _ := C.countable (fun n => (r n).countable)
  let T : Ext P := ⟨C.top,(C.atLevel 0).comp (r 0).i⟩
  have ht (n : ℕ) (x : P.D) : (C.atLevel n).d ((r n).i.d x) = T.i.d x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← hf n, C.agree, ih]
  exact ⟨T,fun n => (h n).2.trans ⟨C.atLevel (n+1),ht (n+1)⟩⟩

theorem together {ι : Type*} [Countable ι] [Nonempty ι] (q : ι → Ext P) :
    ∃ T, ∀ n, (q n).Fits T := by
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  obtain ⟨T,hT⟩ := sequence (q ∘ e)
  exact ⟨T,fun j => by obtain ⟨n,rfl⟩ := he j; exact hT n⟩

end Ext
end Piece
end
end FreeCenter
