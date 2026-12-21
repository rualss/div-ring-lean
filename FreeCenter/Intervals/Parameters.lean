module

public import FreeCenter.Intervals.All
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! The parameter choice in `con:initial`, `lem:diff`, `prop:limit`.
The construction is existential in the words. For every countable
free abelian group one can choose countably many admissible words.
This also isolates what goes wrong with demanding a solution word
when there are no U and β parameters at all. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w}

namespace Initial

open SkewGroup FreeAction

attribute [local instance] firstShift onRows onFirst onLetters onLetters_comm

/-- A regular orbit of letters for each natural number. -/
def chosen (G : Type*) [Group G] (i : ℕ) : FreeGroup (G × ℕ) := FreeGroup.of (1,i)

theorem chosen_reps (G : Type*) [Group G] : Representatives G (chosen G) := by
  refine ⟨fun _ => FreeGroup.of_ne_one _,?_,?_⟩
  · intro j g he
    rw [chosen,moveWord,FreeGroup.map.of] at he
    have hh : g*1 = 1 := congrArg Prod.fst (FreeGroup.of_injective he)
    rwa [mul_one] at hh
  · intro i j g he
    rw [chosen,chosen,moveWord,FreeGroup.map.of] at he
    exact congrArg Prod.snd (FreeGroup.of_injective he)

/-- No assumption about finding a word or supplying a spare letter.
The basis G × ℕ is countably infinite. The ordinary and enlarged
constructions each allow the extra graded diagram at the point. -/
theorem assignments (k : Type v) (C : Type u) (G : Type z) [Field k]
    [DivisionRing C] [Algebra k C] [CommGroup G] [Module.Free ℤ (Additive G)]
    [Countable C] [Countable G] :
    let _ := uniqueProds_of_free G
    let T := initialTower k C G (G × ℕ)
    let S := start T (chosen G) (chosen_reps G)
    Countable (G × ℕ) ∧ Infinite (G × ℕ) ∧
    ∀ R : Piece.Ext S.P,
      (∃ (I : IntervalChain S) (L : Limits I) (a : R.Q.Arrow L.B₀),
        (∀ x, a.d (R.i.d x) = L.atZero.d x) ∧ DifferenceClosed L.σ) ∧
      Nonempty (Completion S R) := by
  let _ := uniqueProds_of_free G
  let T := initialTower k C G (G × ℕ)
  let S := start T (chosen G) (chosen_reps G)
  have : Countable S.P.E := point_countable T
  refine ⟨inferInstance,inferInstance,fun R => ⟨?_,Start.complete.{max u z,v,0} S R⟩⟩
  obtain ⟨I,g,hg⟩ := Start.original.{max u z,v,0} S R
  obtain ⟨L⟩ := Limits.exists_limits I
  exact ⟨I,L,(L.even.atLevel 1).comp g,fun x =>
    (congrArg (L.even.atLevel 1).d (hg x)).trans (L.even.agree 0 _), L.difference_closed⟩

end Initial

/-- A check on the quantifier over parameters at lines 689–698.
If only c remains, every word in all its shifts and reflections
is shift-fixed. It cannot solve −g + σ(g) = 1, an equation of order
one with nonzero end coefficients over every division ring. -/
theorem no_word_from_fixed {E : Type*} [DivisionRing E] (σ : E ≃+* E)
    (c : Eˣ) (maps : Set (E ≃+* E)) (hs : σ (c : E) = c)
    (hm : ∀ f ∈ maps, f (c : E) = c) :
    (-1 : E) * 1 ≠ 0 ∧
    ∀ g ∈ Subgroup.closure ((fun f : E ≃+* E => Units.map f.toRingHom.toMonoidHom c) '' maps),
      (-1 : E) * (g : E) + 1 * σ (g : E) ≠ 1 := by
  refine ⟨by simp,fun g hg => ?_⟩
  have he : σ (g : E) = g := by
    induction hg using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨f,hf,rfl⟩ := ha
      change σ (f c) = f c
      rw [hm f hf,hs]
    | one => rw [Units.val_one,map_one]
    | mul x y _ _ hx hy => rw [Units.val_mul,map_mul,hx,hy]
    | inv x _ hx => rw [Units.val_inv_eq_inv_val,map_inv₀,hx]
  rw [he,neg_mul,one_mul,neg_add_cancel]
  exact zero_ne_one

end
end FreeCenter
