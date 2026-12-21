module

public import FreeCenter.DiagonalTest

/-! Freeness of the full family b_{v,j} of `lem:params`, step 1. -/

@[expose] public section

namespace FreeCenter

open LetterRing

variable {k A D S ι α : Type*} [Field k] [DivisionRing A] [DivisionRing D]
  [Algebra k A] [Algebra k D] [Ring S]

theorem Linked.units_inv {R : Type*} [Ring R] [IsStablyFiniteRing S] {i : R →+* D} {j : R →+* S}
    {x : Dˣ} {y : Sˣ} (h : Linked i j (x : D) (y : S)) : Linked i j (↑x⁻¹ : D) (↑y⁻¹ : S) := by
  rw [Units.val_inv_eq_inv_val]
  exact h.inv x.ne_zero y.mul_inv

theorem Linked.word {R : Type*} [Ring R] [IsStablyFiniteRing S] {i : R →+* D} {j : R →+* S}
    (a : α → Dˣ) (b : FreeGroup α →* Sˣ)
    (h : ∀ t, Linked i j (a t : D) (b (FreeGroup.of t) : S)) (v : FreeGroup α) :
    Linked i j (FreeGroup.lift a v : D) (b v : S) := by
  induction v using FreeGroup.induction_on with
  | one => rw [map_one, map_one, Units.val_one, Units.val_one]; exact Linked.one ..
  | of t => rw [FreeGroup.lift_apply_of]; exact h t
  | inv_of t ih => rw [map_inv, map_inv]; exact ih.units_inv
  | mul u v hu hv => rw [map_mul, map_mul, Units.val_mul, Units.val_mul]; exact hu.mul hv

/-- The nonzero parameter b_{v,j}. -/
def wordDifference (w : ℤ × α → Dˣ) (v : FreeGroup α) (j : ℤ) : Dˣ :=
  FreeGroup.lift (fun e => w (j,e)) v * (FreeGroup.lift (fun e => w (j+2,e)) v)⁻¹

namespace DiagonalTest

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Test the words against any finite quotient that separates their
indices. All integer translates are included in this single statement. -/
theorem parameter_test (a : A →ₐ[k] D) (w : ℤ × α → Dˣ)
    (hw : FreeLetters a (fun p => (w p : D)))
    (v : ι → FreeGroup α) (q : FreeGroup α →* G)
    (hq : Function.Injective (q ∘ v)) (hn : ∀ t, q (v t) ≠ 1) :
    FreeLetters a (fun p : ι × ℤ => (wordDifference w (v p.1) p.2 : D)) := by
  let c := freeCoeff k A (ℤ × G)
  let u (j : ℤ) (x : G) := Units.mk0 _ ((freeVar_free k A (ℤ × G)).distinct.2 (j,x))
  let C := (Matrix.scalarAlgHom G k).comp c
  let test (j) := (MulAut.conj (diagUnit (u j))).toMonoidHom.comp ((permUnit _).comp q)
  let y (p : ℤ × α) := (test p.1 (FreeGroup.of p.2) : Matrix G G (FreeField k A (ℤ × G)))
  let I := (eval a (fun p => (w p : D))).toRingHom
  let J := (eval C y).toRingHom
  have he (j : ℤ) (t : FreeGroup α) :
      Linked I J (FreeGroup.lift (fun e => w (j,e)) t : D)
        (test j t : Matrix G G (FreeField k A (ℤ × G))) :=
    Linked.word _ _ (fun e => linked_letter a C _ y (j,e)) _
  let M (p : ι × ℤ) (x : G) :=
    (ratio (u p.2) (q (v p.1)) x : FreeField k A (ℤ × G)) *
      (ratio (u (p.2+2)) (q (v p.1)) x : FreeField k A (ℤ × G))⁻¹
  have hm (x : G) : FreeLetters c (fun p => M p x) := by
    let e := fun l => (q (v l))⁻¹ * x
    have hi : Function.Injective e := fun _ _ h => hq (inv_injective (mul_right_cancel h))
    have hx (l) : e l ≠ x := fun h =>
      hn l (inv_eq_one.mp (mul_right_cancel (h.trans (one_mul x).symm)))
    have hh := (freeVar_free k A (ℤ × G)).diagonal_ratios x e hi hx
    simpa only [M, ratio, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, u, e] using hh
  apply FreeLetters.of_linked (j := J) hw.inverts (fun t => linked_coeff a C _ y t) _
    (eval_inverts c M hm)
  intro p
  have hl := (he p.2 (v p.1)).mul (he (p.2+2) (v p.1)).units_inv
  rw [← difference]
  exact hl

end DiagonalTest

/-- `lem:params`, lines 598–615. For every injective family of nonidentity
words, all step-two differences are simultaneously free over the whole
coefficient division ring. -/
theorem free_word_differences {a : A →ₐ[k] D} {w : ℤ × α → Dˣ}
    (hw : FreeLetters a (fun p => (w p : D)))
    (v : ι → FreeGroup α) (hv : Function.Injective v) (hn : ∀ t, v t ≠ 1) :
    FreeLetters a (fun p : ι × ℤ => (wordDifference w (v p.1) p.2 : D)) := by
  classical
  apply FreeLetters.of_finite_left
  intro s hs
  obtain ⟨G, _, _, q, _, hq⟩ := FiniteShift.quotient _ ((hs.image v).insert 1)
  have he (j : s) : v j ∈ insert (1 : FreeGroup α) (v '' s) := Or.inr ⟨j, j.prop, rfl⟩
  apply DiagonalTest.parameter_test a w hw (fun j : s => v j) q
  · intro j l h
    exact Subtype.ext (hv (hq (he j) (he l) h))
  · intro j h
    exact hn _ (hq (he j) (Set.mem_insert _ _) (h.trans (map_one q).symm))

end FreeCenter
