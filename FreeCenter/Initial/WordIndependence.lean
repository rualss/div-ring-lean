module

public import FreeCenter.Initial.Base
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! Distinct reduced words are linearly independent over the coefficient
division ring. This proves the nontrivial word hypothesis needed for
the conjugacy clause in `prop:posgen`, lines 996–998. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


variable {R A D S : Type*} [Ring R] [DivisionRing A] [DivisionRing D] [Ring S]

theorem Linked.transfer_zero [Nontrivial S] [IsStablyFiniteRing S] {i : R →+* D} {j : R →+* S}
    {y : S} (h : Linked i j 0 y) (hi : InvertsFull i) : y = 0 := by
  obtain ⟨n,_,_,_,_,_,a,b⟩ := h
  exact b.eq_zero fun h => not_isUnit_zero (a.border.mp (hi _ _ h))

theorem Linked.sum_ring {ι : Type*} {i : R →+* D} {j : R →+* S}
    (s : Finset ι) {x : ι → D} {y : ι → S} (h : ∀ l ∈ s, Linked i j (x l) (y l)) :
    Linked i j (∑ l ∈ s, x l) (∑ l ∈ s, y l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .zero _ _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun l hl => h _ (Finset.mem_insert_of_mem hl)))

open DiagonalTest LetterRing

variable {k α ι : Type*} [Field k] [Algebra k A] [Algebra k D]

theorem FreeLetters.word_independent {a : A →ₐ[k] D} {x : α → Dˣ}
    (h : FreeLetters a (fun j => (x j : D))) (e : ι → FreeGroup α)
    (he : Function.Injective e) (s : Finset ι) (c : ι → A)
    (hc : ∑ l ∈ s, a (c l) * FreeGroup.lift x (e l) = (0 : D)) :
    ∀ l ∈ s, c l = 0 := by
  classical
  obtain ⟨G,_,_,q,_,hq⟩ := FiniteShift.quotient _ (s.finite_toSet.image e)
  let i : A →ₐ[k] Matrix G G A := Matrix.scalarAlgHom G k
  let u := (permUnit A).comp q
  let y (j : α) := (u (FreeGroup.of j) : Matrix G G A)
  let f := (eval a (fun j => (x j : D))).toRingHom
  let g := (eval i y).toRingHom
  have hw (l) : Linked f g (FreeGroup.lift x (e l) : D) (u (e l) : Matrix G G A) :=
    Linked.word x u (fun j => linked_letter a i _ y j) _
  have hz : Linked f g (∑ l ∈ s, a (c l) * (FreeGroup.lift x (e l) : D))
      (∑ l ∈ s, i (c l) * (u (e l) : Matrix G G A)) :=
    Linked.sum_ring _ (fun l _ => (linked_coeff a i _ y (c l)).mul (hw l))
  rw [hc] at hz
  have hz' := hz.transfer_zero h.inverts
  intro l hl
  have hentry (b : A) (v : FreeGroup α) :
      (i b * (u v : Matrix G G A)) (q (e l)) 1 = if q v = q (e l) then b else 0 := by
    change (Matrix.diagonal (fun _ : G => b) * perm A (q v) : Matrix G G A) (q (e l)) 1 = _
    rw [Matrix.diagonal_mul]
    change b * (if 1 = (q v)⁻¹*q (e l) then 1 else 0) = _
    rw [mul_ite,mul_one,mul_zero,eq_comm (a := (1 : G)),inv_mul_eq_one]
  have H := congrArg (fun M => M (q (e l)) 1) hz'
  rw [Matrix.sum_apply,Matrix.zero_apply,Finset.sum_eq_single_of_mem l hl] at H
  · simpa only [hentry,↓reduceIte] using H
  · intro j hj hn
    rw [hentry,ite_eq_right]
    exact fun ht => hn (he (hq ⟨j,hj,rfl⟩ ⟨l,hl,rfl⟩ ht))

theorem FreeLetters.word_transcendental {a : A →ₐ[k] D} {x : α → Dˣ}
    (h : FreeLetters a (fun j => (x j : D))) {v : FreeGroup α} (hv : v ≠ 1) :
    Transcendental k (FreeGroup.lift x v : D) := by
  rintro ⟨p,hp,he⟩
  rw [Polynomial.aeval_eq_sum_range] at he
  have hz := h.word_independent (x := x) (fun n : ℕ => v^n)
    (IsMulTorsionFree.pow_right_injective hv) (Finset.range (p.natDegree+1))
    (fun n => algebraMap k A (p.coeff n)) (by
      simpa only [AlgHom.commutes,map_pow,Units.val_pow_eq_pow_val,Algebra.smul_def] using he)
    p.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))
  rw [Polynomial.coeff_natDegree,map_eq_zero_iff _ (algebraMap k A).injective] at hz
  exact Polynomial.leadingCoeff_ne_zero.mpr hp hz

namespace Initial

open SkewGroup FreeAction

attribute [local instance] onRows onFirst onLetters onLetters_comm

variable {k C G α : Type*} [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α] (T : Tower (rho k C G α))


theorem r_trans {v : FreeGroup α} (hv : v ≠ 1) :
    Transcendental k (r T 0 v : T.Ω) := by
  apply (transcendental_map_iff (bothMap T)).mpr
  apply FreeLetters.word_transcendental (x := fun e => rUnit k C (0,e))
    (a := freeCoeff k C (Rows α)) _ hv
  exact (freeVar_free k C (Rows α)).reindex (fun e => .inl (0,e)) (by
    intro e f he; exact (Prod.mk.inj (Sum.inl.inj he)).2)

theorem R0_trans {v : FreeGroup α} (hv : v ≠ 1) :
    Transcendental k (R0 T v : CoeffField k C G α) := by
  apply (transcendental_map_iff (coeff T)).mp
  rw [← umap_val,R0_eq]
  exact r_trans T hv

end Initial
end
end FreeCenter
