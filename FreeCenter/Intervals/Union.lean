module

public import FreeCenter.Intervals.Countable
public import FreeCenter.GradedChain

/-! Increasing unions of graded pieces with a common odd unit, for
`aux:schedule` and both limits of `prop:limit`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


namespace Piece

variable {k : Type v} [Field k] (P : ℕ → Piece.{u} k)
    (f : ∀ n, (P n).Arrow (P (n+1)))

structure Union where
  top : Piece.{u} k
  atLevel : ∀ n, (P n).Arrow top
  agree : ∀ n x, (atLevel (n+1)).d ((f n).d x) = (atLevel n).d x
  cover : ∀ x : top.D, ∃ n y, (atLevel n).d y = x

theorem union_exists : Nonempty (Union P f) := by
  let C : GradedChain.{u} :=
    { D := fun n => (P n).D
      gr := fun n => (P n).G
      inc := fun n => (f n).d.toRingHom
      graded := fun n => (f n).graded }
  have hc (n c) : C.of n (algebraMap k (P n).D c) = C.of 0 (algebraMap k (P 0).D c) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← (f n).d.commutes]
      exact (C.of_inc n _).trans ih
  have he (c : k) (x : C.Limit) : C.of 0 (algebraMap k (P 0).D c) * x =
      x * C.of 0 (algebraMap k (P 0).D c) := by
    induction x using C.induction with
    | h n x =>
      rw [← hc n,← map_mul,← map_mul]
      exact congrArg (C.of n) (Algebra.commutes c (show (P n).D from x))
  let _ := ((C.of 0).comp (algebraMap k (P 0).D)).toAlgebra' he
  let i (n : ℕ) : (P n).D →ₐ[k] C.Limit := { toRingHom := C.of n, commutes' := hc n }
  let t := umap (i 0) (P 0).s
  have hs : C.grading.Odd t := (C.of_graded 0).odd (P 0).odd
  have hk (a : k) : C.grading.Even (algebraMap k C.Limit a) :=
    (C.of_graded 0).even ((P 0).scalars _)
  let T := Piece.full C.grading hk t hs
  have ht (n : ℕ) : umap (i n) (P n).s = t := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← (f n).odd]
      exact (Units.ext (C.of_inc n (P n).s)).trans ih
  choose g hg using fun n => Arrow.of_graded (P := P n) (Q := T) (i n) (C.of_graded n) (ht n)
  refine ⟨⟨T,g,?_,?_⟩⟩
  · intro n x
    rw [hg,hg]
    exact C.of_inc n x
  · intro x
    induction x using C.induction with
    | h n a => exact ⟨n,a,by rw [hg]; rfl⟩

namespace Union

variable {P f} (C : Union P f)

theorem agree_even (n) (x : (P n).E) :
    (C.atLevel (n+1)).e ((f n).e x) = (C.atLevel n).e x := by
  apply C.top.injective
  rw [← Arrow.inc,← Arrow.inc,C.agree,Arrow.inc]

theorem cover_even (x : C.top.E) : ∃ n y, (C.atLevel n).e y = x := by
  obtain ⟨n,y,hy⟩ := C.cover (C.top.inc x)
  have he : (P n).G.Even y := by
    have hg := (C.atLevel n).graded y
    have hx := C.top.isEven x
    change C.top.G.proj ((C.atLevel n).d y) = (C.atLevel n).d _ at hg
    rw [hy,hx] at hg
    exact (C.atLevel n).d.toRingHom.injective (hg.symm.trans (map_zero _).symm)
  obtain ⟨a,rfl⟩ := (P n).pull he
  exact ⟨n,a,C.top.injective (by rw [← Arrow.inc,hy])⟩

theorem countable (hh : ∀ n, Countable (P n).E) : Countable C.top.E := by
  let _ : ∀ n, Countable (P n).E := hh
  apply Function.Surjective.countable (f := fun a : Σ n, (P n).E => (C.atLevel a.1).e a.2)
  intro x
  obtain ⟨n,a,rfl⟩ := C.cover_even x
  exact ⟨⟨n,a⟩,rfl⟩

theorem mono : Monotone (fun n => Set.range (C.atLevel n).d) := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨a,rfl⟩
  exact ⟨_,C.agree n a⟩

theorem mono_even : Monotone (fun n => Set.range (C.atLevel n).e) := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨a,rfl⟩
  exact ⟨_,C.agree_even n a⟩

theorem finite_stage {S : Set C.top.D} (hs : S.Finite) :
    ∃ n, S ⊆ Set.range (C.atLevel n).d := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert a S _ _ ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,y,rfl⟩ := C.cover a
    exact ⟨max m n, Set.insert_subset (C.mono (le_max_left _ _) ⟨y,rfl⟩)
      (hn.trans (C.mono (le_max_right _ _)))⟩

theorem finite_even {S : Set C.top.E} (hs : S.Finite) :
    ∃ n, S ⊆ Set.range (C.atLevel n).e := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert a S _ _ ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,y,rfl⟩ := C.cover_even a
    exact ⟨max m n, Set.insert_subset (C.mono_even (le_max_left _ _) ⟨y,rfl⟩)
      (hn.trans (C.mono_even (le_max_right _ _)))⟩

end Union
end Piece
end
end FreeCenter
