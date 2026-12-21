module

public import FreeCenter.Graph.Algorithm

/-! The Turing reduction of `thm:graph`(b), with one program fixed
before choosing the quotient. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Graph


namespace Data

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] {S : Set ℕ}
    {M : Model.{u} k C} (d : Data S M)

open WP
open scoped Computability

theorem powers {w : M.Eˣ}
    (hw : ∀ i : ℤ, MulAut.conj w (d.p (seq i)) = d.p (seq (i+1))) (n : ℕ) :
    d.p (seq n) = MulAut.conj (w^n) (d.p (seq 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ,← hw,ih,pow_succ',map_mul]
    rfl

theorem words {x y : M.N} (h : PositivePair x y) :
    ∃ p : Program, (∀ n : ℕ, eval x y (p.a n) = d.first (seq n)) ∧
      eval x y p.b = d.second star := by
  obtain ⟨w,hw⟩ := d.motion
  obtain ⟨u,hu⟩ := onto h (M.eUnits w)
  obtain ⟨v,hv⟩ := onto h (M.eUnits w⁻¹)
  obtain ⟨r,hr⟩ := onto h (M.eUnits (d.p (seq 0)))
  obtain ⟨s,hs⟩ := onto h (M.eUnits (d.p (seq 0))⁻¹)
  obtain ⟨t,ht⟩ := onto h M.Y
  obtain ⟨b,hb⟩ := onto h (d.second star)
  let a (n : ℕ) := (power u n ++ r ++ power v n) ++ t ++ (power u n ++ s ++ power v n)
  have hc (z : W) : Primrec fun n => power u n ++ z ++ power v n :=
    Primrec.list_append.comp (Primrec.list_append.comp (power_pr u) (Primrec.const z)) (power_pr v)
  have ha : Primrec a :=
    Primrec.list_append.comp (Primrec.list_append.comp (hc r) (Primrec.const t)) (hc s)
  refine ⟨⟨a,ha,b⟩,fun n => ?_,hb⟩
  change eval x y (a n) = _
  rw [first_eq,d.powers hw,MulAut.conj_apply,MulAut.conj_apply]
  simp only [a,eval_append,eval_power,hu,hv,hr,hs,ht,
    map_mul,map_inv,map_pow,mul_inv_rev,inv_inv,inv_pow]
  simp only [mul_assoc]

include d in
theorem program {x y : M.N} (h : PositivePair x y) :
    ∃ p : Program, ∀ {H : Type v} [Group H] [Nontrivial H] (f : M.N →* H),
      Function.Surjective f → p.Valid (f x) (f y) S := by
  obtain ⟨p,hp,hb⟩ := d.words h
  refine ⟨p,?_⟩
  intro H _ _ f hf
  refine ⟨h.image _ hf,?_,?_,?_⟩
  · intro n hn
    rw [eval_map,eval_map,hp,hb]
    exact d.quotient_pair f hf (x := .inl (seq n)) (y := .inr star) ((encoded S n).mpr hn)
  · intro n
    rw [eval_map,eval_map,hp,hb]
    exact fun he => (encoded S n).mp ((d.group_iff f hf (.inl (seq n)) (.inr star)).mp he)
  · intro n hn
    rw [eval_map,eval_map,hp,hb]
    exact d.obstruction f hf (x := .inl (seq n)) (y := .inr star)
      (fun he => hn ((encoded S n).mp he))

include d in
/-- The oracle changes with K. The queries and the search program
are the same in all cases. -/
theorem uniform (j : M.ι) :
    ∃ s : Search, ∀ (K : Subgroup M.N) [K.Normal], K ≠ ⊤ →
      let f := QuotientGroup.mk' K
      let B := problem (f M.Y) (f (M.Z j))
      s.run (bit B) = oracle S ∧ oracle S ≤ᵀ oracle B := by
  obtain ⟨p,hp⟩ := d.program.{_,u} (M.pair j)
  refine ⟨p.search,?_⟩
  intro K _ hk
  have : Nontrivial (M.N ⧸ K) := QuotientGroup.nontrivial_iff.mpr hk
  exact (hp _ (QuotientGroup.mk'_surjective K)).reduction

end Data
end Graph
end
end FreeCenter
