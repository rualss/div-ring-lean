module

public import FreeCenter.Density.Fraction

/-! Theorem 6, `thm:dense`, with the bound in all four slots of
the left fraction. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I)

open Twins Twins.Series Plane

variable [Nonempty ι]

open scoped commutatorElement

theorem short_fraction {g : L.twins.N} (hg : g.val ∉ Scalars k L.twins.D)
    (a : L.twins.D) : ShortFraction g a := by
  have hn : g ≠ 1 := fun e => hg (by rw [e,Subgroup.coe_one]; exact one_mem _)
  by_cases ha : a = 0
  · rw [ha]; exact .zero hn
  by_cases hb : a = -1
  · rw [hb]; exact .neg_one hn
  let z := Units.mk0 a ha
  obtain ⟨p,q,r,s,y,hy,hx⟩ := L.correction hg z hb
  obtain ⟨i,j,hij⟩ := L.translated_separating hg z hx
  obtain ⟨hm,hm'⟩ := ConjugateLength.twice g i j z
  exact ShortFraction.finish (ConjugateLength.quad g p q r s) hy hm hm' hij

theorem theorem_six (M : Subgroup L.twins.N) [M.Normal] {g : L.twins.N} (hm : g ∈ M)
    (hg : g.val ∉ Scalars k L.twins.D) :
    (M.map L.twins.matrixN).topologicalClosure = L.twins.H ∧
    Fractions M g = (Set.univ : Set L.twins.D) := by
  refine ⟨(L.factor_four M hm hg).2,Set.eq_univ_of_forall (fun a => ?_)⟩
  exact (L.short_fraction hg a).mem hm

end Limits
end
end FreeCenter
