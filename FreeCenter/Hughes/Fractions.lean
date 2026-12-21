module

public import FreeCenter.Hughes.Columns
public import FreeCenter.FractionExistence

/-! Existence of full-matrix fractions over a free group, as required
in `rem:L537`. The rank and coefficient action are unrestricted. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


open SkewMonoidAlgebra TreeDistance

variable {A G : Type*} [DivisionRing A] [Group G] [MulSemiringAction G A]
  {m n : Type} [Fintype m] [Fintype n]

local notation "R" => SkewMonoidAlgebra A G

theorem rankSplit_of_tree (T : TreeDistance G) : RankSplit R := by
  classical
  apply rankSplit_of_pivots (fun _ _ x => T.cost (words x))
  intro m n _ _ M hn
  unfold ReducedColumns at hn
  push Not at hn
  obtain ⟨v,hv,j,hj,i,hi⟩ := hn
  obtain ⟨a,ha⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hi)
  obtain ⟨g,hg⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hj)
  have he : ∃ p ∈ terms v, (words (M.col p.1)).Nonempty :=
    ⟨(j,g),mem_terms.mpr hg,a,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩⟩
  obtain ⟨Q,hQ,p,hp,hu,hc⟩ := T.select (fun j => words (M.col j)) (terms v) he
  exact ⟨p.1,_,part_unit _ _ hQ hp hu,hc _ (overlap _ _ hv _ hQ)⟩

theorem rankSplit [IsFreeGroup G] : RankSplit R := rankSplit_of_tree (tree G)

/-- Full-matrix fractions for both skew group rings in the free
nonabelian analogue of `lem:coeff`. -/
theorem fractions (A : Type u) (G : Type v) [DivisionRing A] [Group G]
    [IsFreeGroup G] [MulSemiringAction G A] :
    ∃ (F : Type (max u v)) (_ : DivisionRing F) (i : SkewMonoidAlgebra A G →+* F),
      FullFraction i :=
  rankSplit.exists_fraction

end Hughes
end
end FreeCenter
