module

public import FreeCenter.Limit.Conclusion
public import FreeCenter.Intervals.Original

/-! The interval clauses `con:segments` and `aux:reserve` without the
additional point letters of §9 and on their common generalization. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

/-- The generation formula written with θ rather than the right face. -/
theorem Piece.Edge.Generates.reflected {P Q : Piece.{u} k} {e : P.Edge Q} (h : e.Generates) :
    generated k (Set.range e.left ∪ Set.range (Q.θ ∘ e.left)) = ⊤ := by
  have he : Set.range (Q.θ ∘ e.left) = Set.range e.right := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨_,(e.theta_left a).symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,(e.right_apply a).symm⟩
  apply top_unique
  rw [← show Subfield.closure _ = ⊤ from h,he]
  exact Subfield.closure_mono Set.subset_union_right

namespace Limits

variable (L : Limits I)

/-- The right embedding is the composition of the two reflections
in lines 648–650. -/
theorem shift_by_faces (i : ℤ) (n) (x : (I.D n).E) :
    L.interval i (n+1) ((I.D (n+1)).θ ((I.edge n).left ((I.D n).θ.symm x))) =
      L.σ (L.interval i n x) :=
  (L.right_face i n x).trans (L.translate i n x).symm

theorem point_onto_even : Function.Surjective I.point.e := by
  intro x
  obtain ⟨a,ha⟩ := I.point_onto ((I.D 0).inc x)
  have he : S.P.G.Even a := by
    have hg := I.point.graded a
    change (I.D 0).G.proj (I.point.d a) = I.point.d _ at hg
    rw [ha,(I.D 0).isEven] at hg
    exact I.point.d.toRingHom.injective (hg.symm.trans (map_zero _).symm)
  obtain ⟨b,rfl⟩ := S.P.pull he
  exact ⟨b,(I.D 0).injective ((I.point.inc _).symm.trans ha)⟩

theorem singleton_map (i : ℤ) :
    (L.interval i 0).comp I.point.e = L.pt i := by
  apply AlgHom.ext
  intro x
  rw [AlgHom.comp_apply,I.point_eq,L.interval_pt _ _ _ le_rfl,Nat.cast_zero,add_zero]

/-- At every left endpoint, the chosen reserve consists of a word in
each prescribed family and remains jointly free over the whole interval
to the right. -/
theorem word_reserve (i : ℤ) (n : ℕ) :
    ∃ x : ι → S.P.Eˣ, (∀ j, x j ∈ S.words j) ∧
      FreeLetters (L.interval (i+1) n) (fun j => L.pt i (x j)) := by
  obtain ⟨x,hx,h⟩ := I.reserve n
  have hf := (freeLetters_map_iff (L.interval i (n+1)) _ _).mpr h
  have he : (L.interval i (n+1)).comp (I.edge n).right = L.interval (i+1) n :=
    AlgHom.ext (L.right_face _ _)
  rw [he] at hf
  refine ⟨x,hx,?_⟩
  convert hf using 1
  funext p
  simp only [Function.comp_apply,interval_pt _ _ _ _ (Nat.zero_le _),Nat.cast_zero,add_zero]

end Limits

namespace Initial

open SkewGroup FreeAction

attribute [local instance] onRows onFirst onLetters onLetters_comm

/-- All lengths of `con:segments` and the unions of `prop:limit`,
starting at Ω itself. The chosen set has a word available for the
assignments of `lem:diff`. No enlargement of the singleton is used. -/
theorem original (k : Type v) (C : Type u) (G : Type z) {α : Type w} [Field k]
    [DivisionRing C] [Algebra k C] [CommGroup G] [Module.Free ℤ (Additive G)] [MulAction G α]
    [Countable C] [Countable G] [Countable α] (V : Set (FreeGroup α)) [Nonempty V]
    (hv : Representatives G (fun j : V => j.val)) :
    let _ := uniqueProds_of_free G
    let T := initialTower k C G α
    let S := start T (fun j : V => j.val) hv
    ∀ R : Piece.Ext S.P, ∃ (I : IntervalChain S) (L : Limits I) (a : R.Q.Arrow L.B₀),
      ∀ x, a.d (R.i.d x) = L.atZero.d x := by
  let _ := uniqueProds_of_free G
  let T := initialTower k C G α
  let S := start T (fun j : V => j.val) hv
  have : Countable S.P.E := point_countable T
  dsimp only
  intro R
  obtain ⟨I,g,hg⟩ := Start.original.{max u z,v,w} S R
  obtain ⟨L⟩ := Limits.exists_limits I
  exact ⟨I,L,(L.even.atLevel 1).comp g,fun x =>
    (congrArg (L.even.atLevel 1).d (hg x)).trans (L.even.agree 0 _)⟩

end Initial
end
end FreeCenter
