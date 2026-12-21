module

public import FreeCenter.Intervals.Realize

/-! Descending systems to a single finite stage and proving graded EC
of the union in `prop:limit`(d). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


open FirstOrder

namespace System

variable {V W ι κ : Type*}

def relabel (S : System V ι) (g : V → W) (u : ι → κ) : System W κ :=
  let f := Language.Term.relabel (L := Language.ring) (Sum.map g u)
  { eqs := Prod.map f f '' S.eqs
    neqs := Prod.map f f '' S.neqs
    finite_eqs := S.finite_eqs.image _
    finite_neqs := S.finite_neqs.image _ }

theorem solved_relabel [DivisionRing V] [DivisionRing W] (S : System V ι) (u : ι → κ)
    (i : V →+* W) (x : κ → W) :
    (S.relabel id u).Solved i x ↔ S.Solved i (x ∘ u) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing W
  have he : Sum.elim i x ∘ Sum.map (id : V → V) u = Sum.elim i (x ∘ u) := by
    funext a
    cases a <;> rfl
  simp only [Solved,relabel,Set.forall_mem_image,Prod.map_fst,Prod.map_snd,Term.eval,
    Language.Term.realize_relabel,he]

theorem fixed_term [DecidableEq V] (t : Term V ι) (g : V → V)
    (h : ∀ a ∈ t.varFinsetLeft, g a = a) :
    t.relabel (Sum.map g id) = t := by
  induction t with
  | var a =>
    rcases a with a | b
    · simp [h a (by simp [Language.Term.varFinsetLeft])]
    · rfl
  | func f t ih =>
    rw [Language.Term.relabel]
    congr 1
    funext j
    apply ih
    intro a ha
    exact h a (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ha⟩)

/-- A finite parameter set through which the entire system factors.
The retraction outside that set need not be a homomorphism. -/
theorem finite_parameters [DivisionRing V] (S : System V ι) :
    ∃ X : Set V, X.Finite ∧
      ∀ (W : Type u) [DivisionRing W] (i : W →+* V), X ⊆ Set.range i →
        ∃ T : System W ι, T.map i = S := by
  classical
  let supp (p : Term V ι × Term V ι) := (p.1.varFinsetLeft ∪ p.2.varFinsetLeft : Finset V)
  let X : Set V := ⋃ p ∈ S.eqs ∪ S.neqs, (supp p : Set V)
  have hx : X.Finite :=
    (S.finite_eqs.union S.finite_neqs).biUnion (fun p _ => (supp p).finite_toSet)
  refine ⟨X,hx,?_⟩
  intro W _ i hi
  let g := Function.invFun i
  have hg (a) (ha : a ∈ X) : i (g a) = a := by
    obtain ⟨a,rfl⟩ := hi ha
    rw [show g (i a) = a from Function.leftInverse_invFun i.injective a]
  let f := Language.Term.relabel (L := Language.ring) (Sum.map g (id : ι → ι))
  let p := Prod.map f f
  let q := Prod.map (Term.map (ι := ι) i) (Term.map (ι := ι) i)
  have hp (t : Term V ι) (ht : ∀ a ∈ t.varFinsetLeft, a ∈ X) :
      Term.map i (f t) = t := by
    have hc : Sum.map i (id : ι → ι) ∘ Sum.map g id = Sum.map (i ∘ g) id := by
      funext a
      cases a <;> rfl
    unfold Term.map f
    rw [Language.Term.relabel_relabel,hc]
    exact fixed_term t _ (fun a ha => hg a (ht a ha))
  have he (T : Set (Term V ι × Term V ι)) (ht : T ⊆ S.eqs ∪ S.neqs) : q '' (p '' T) = T := by
    rw [Set.image_image]
    refine (Set.image_congr (g := id) (s := T) ?_).trans (Set.image_id _)
    intro a ha
    have hs (b) (hb : b ∈ supp a) : b ∈ X :=
      Set.mem_biUnion (ht ha) hb
    exact Prod.ext (hp a.1 (fun _ h => hs _ (Finset.mem_union.mpr (Or.inl h))))
      (hp a.2 (fun _ h => hs _ (Finset.mem_union.mpr (Or.inr h))))
  refine ⟨S.relabel g id,?_⟩
  have eq := he _ Set.subset_union_left
  have ne := he _ Set.subset_union_right
  cases S
  unfold relabel System.map
  dsimp only
  congr 1

end System

namespace Piece.Union

variable {k : Type v} [Field k] {P : ℕ → Piece.{u} k}
  {f : ∀ n, (P n).Arrow (P (n+1))} (C : Union P f)

/-- Graded existential closure of the union. One may omit an initial
finite segment of the schedule. -/
theorem gradedEC (bound : ℕ) (h : ∀ n, bound ≤ n → (f n).Realizes) :
    GradedEC k C.top.G := by
  classical
  refine ⟨C.top.scalars,?_⟩
  intro W _ H i hi hg ι _ S p x hx hp
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let T := S.relabel id e
  obtain ⟨X,hX,hs⟩ := System.finite_parameters.{u} T
  obtain ⟨m,hm⟩ := C.finite_stage hX
  let n := max m bound
  let j := C.atLevel n
  obtain ⟨U,hu⟩ := hs (P n).D j.d.toRingHom (hm.trans (C.mono (le_max_left m bound)))
  have ha : CentralOver k (i.comp j.d.toRingHom) := by
    intro c b
    change i (j.d _) * b = b * i (j.d _)
    rw [j.d.commutes]
    exact hi c b
  have ht : U.Solved (i.comp j.d.toRingHom) (x ∘ e.symm) := by
    rw [← U.solved_map,hu,System.solved_relabel]
    simpa only [Function.comp_def, e.symm_apply_apply] using hx
  have he : H.Matches (p ∘ e.symm) (x ∘ e.symm) := fun _ _ h' => hp _ _ h'
  obtain ⟨y,hy,hy'⟩ := h n (le_max_right _ _) ⟨_,U,p ∘ e.symm⟩ W H _ ha
    (j.graded.comp hg) _ ht he
  let l := C.atLevel (n+1)
  have hq : U.Solved j.d.toRingHom (l.d ∘ y) := by
    have eq : l.d.toRingHom.comp (f n).d.toRingHom = j.d.toRingHom := RingHom.ext (C.agree n)
    rw [← eq]
    exact (U.solved_comp ..).mpr hy
  have hh : T.Solved (RingHom.id _) (l.d ∘ y) := by
    rw [← hu, System.solved_map, RingHom.id_comp]
    exact hq
  refine ⟨(l.d ∘ y) ∘ e,(System.solved_relabel ..).mp hh,?_⟩
  intro a b hb
  exact (l.graded.matches.mpr hy') (e a) b (by simpa only [Function.comp_apply,
    e.symm_apply_apply] using hb)

end Piece.Union
end
end FreeCenter
