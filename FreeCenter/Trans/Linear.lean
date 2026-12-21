module

public import FreeCenter.Intervals.Split

/-! Independent affine combinations in disjoint blocks of letters.
Used for the rank condition in `prop:trans`, lines 1421–1424. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


variable {A D K ι κ : Type*} [DivisionRing A] [DivisionRing D] [DivisionRing K]

theorem Linked.sum {R : Type*} [Ring R] {i : R →+* D} {j : R →+* K}
    (s : Finset ι) {x : ι → D} {y : ι → K} (h : ∀ l ∈ s, Linked i j (x l) (y l)) :
    Linked i j (∑ l ∈ s, x l) (∑ l ∈ s, y l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .zero _ _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun l hl => h _ (Finset.mem_insert_of_mem hl)))

/-- Left span of the rows is the whole coordinate module. -/
def RowSurjective [Fintype ι] (M : ι → κ → A) : Prop :=
  ∀ y : κ → A, ∃ b : ι → A, ∀ j, ∑ l, b l * M l j = y j

/-- This rank condition is preserved by any division-ring embedding. -/
theorem RowSurjective.map [Fintype ι] [Fintype κ] {M : ι → κ → A} (h : RowSurjective M)
    (f : A →+* D) : RowSurjective (fun l j => f (M l j)) := by
  classical
  choose b hb using fun t : κ => h fun j => if t = j then 1 else 0
  intro y
  refine ⟨fun l => ∑ j, y j * f (b j l), fun j => ?_⟩
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← map_mul, ← map_sum, hb, apply_ite f, map_one, map_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

variable {k : Type*} [Field k] [Algebra k A] [Algebra k D]

namespace FreeLetters

/-- Arbitrarily many row operations over the same coefficient field,
allowing different finite sizes and affine terms for each block. -/
theorem linear_blocks {m n : ι → ℕ} {a : A →ₐ[k] D}
    {x : (p : ι) → Fin (m p) → D}
    (hx : FreeLetters a (fun j : Σ p, Fin (m p) => x j.1 j.2))
    (M : (p : ι) → Fin (m p) → Fin (n p) → A) (b : (p : ι) → Fin (n p) → A)
    (h : ∀ p, RowSurjective (M p)) :
    FreeLetters a (fun j : Σ p, Fin (n p) =>
      a (b j.1 j.2) + ∑ l, x j.1 l * a (M j.1 l j.2)) := by
  let c := freeCoeff k A (Σ p, Fin (n p))
  let z := freeVar k A (Σ p, Fin (n p))
  choose u hu using fun p => (h p).map c.toRingHom (fun j => z ⟨p,j⟩ - c (b p j))
  let y (j : Σ p, Fin (m p)) := u j.1 j.2
  have hc := linked_coeff a c (fun j : Σ p, Fin (m p) => x j.1 j.2) y
  have hl := linked_letter a c (fun j : Σ p, Fin (m p) => x j.1 j.2) y
  apply FreeLetters.of_linked hx.inverts hc _ (freeVar_free k A _).inverts
  rintro ⟨p,j⟩
  have hh := (hc (b p j)).add (Linked.sum Finset.univ
    (x := fun l => x p l * a (M p l j)) (y := fun l => u p l * c.toRingHom (M p l j))
    (fun l _ => (hl ⟨p,l⟩).mul (hc _)))
  rw [hu,add_sub_cancel] at hh
  exact hh

/-- Keep any independent auxiliary family when replacing a first
family by words in its own division closure. -/
theorem keep {a : A →ₐ[k] D} {x : ι → D} {z : κ → D}
    (h : FreeLetters a (Sum.elim x z)) {J : Type*} {y : J → D}
    (hy : FreeLetters a y) (hm : ∀ l, y l ∈ letterField a x) :
    FreeLetters a (Sum.elim y z) := by
  obtain ⟨f,hf,hx,hr⟩ := h.left_of_sum.embedding
  have he : f.comp (freeCoeff k A ι) = a := AlgHom.ext hf
  have ht : FreeLetters f z := by
    apply FreeLetters.tail (a := freeCoeff k A ι) (x := freeVar k A ι) _ (freeVar_generates _ _ _)
    rwa [he,show f ∘ freeVar k A ι = x from funext hx]
  exact hy.join_range ht he (fun l => hr.symm ▸ hm l)

end FreeLetters
end
end FreeCenter
