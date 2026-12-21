module

public import FreeCenter.ChangeCoeff
public import FreeCenter.FreePair

/-! Finite support of rational expressions and outerness of shifts,
as in `lem:coeff`, lines 532–534. -/

@[expose] public section

namespace FreeCenter

variable {V A k ι : Type*} [DivisionRing V] [DivisionRing A] [Field k]
  [Algebra k V] [Algebra k A]

/-- Every element uses only finitely many of the given generators. -/
theorem finite_support {X : Set V} {t : ι → V} {x : V}
    (hx : x ∈ Subfield.closure (X ∪ Set.range t)) :
    ∃ S : Set ι, S.Finite ∧ x ∈ Subfield.closure (X ∪ t '' S) := by
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, rfl⟩
    · exact ⟨∅, Set.finite_empty, Subfield.subset_closure (Or.inl hx)⟩
    · exact ⟨{j}, Set.finite_singleton _, Subfield.subset_closure (Or.inr ⟨j, rfl, rfl⟩)⟩
  | one => exact ⟨∅, Set.finite_empty, one_mem _⟩
  | neg x _ h =>
    obtain ⟨S, hs, hx⟩ := h
    exact ⟨S, hs, neg_mem hx⟩
  | inv x _ h =>
    obtain ⟨S, hs, hx⟩ := h
    exact ⟨S, hs, inv_mem hx⟩
  | add x y _ _ h h' | mul x y _ _ h h' =>
    obtain ⟨S, hs, hx⟩ := h
    obtain ⟨T, ht, hy⟩ := h'
    refine ⟨S ∪ T, hs.union ht, ?_⟩
    have hu := Subfield.closure_mono (Set.union_subset_union_right X
      (Set.image_mono (f := t) (Set.subset_union_left (t := T)))) hx
    have hv := Subfield.closure_mono (Set.union_subset_union_right X
      (Set.image_mono (f := t) (Set.subset_union_right (s := S)))) hy
    first | exact add_mem hu hv | exact mul_mem hu hv

/-- A free letter cannot be expressed as a word using only other letters,
including inverses of arbitrary nonzero intermediate expressions. -/
theorem FreeLetters.fresh {i : A →ₐ[k] V} {x : ι → V} (hx : FreeLetters i x)
    {j : ι} {S : Set ι} (hj : j ∉ S) :
    x j ∉ Subfield.closure (Set.range i ∪ x '' S) := by
  classical
  intro he
  let d := fun l => if l = j then (1 : A) else 0
  have ht := hx.affine (fun _ => 1) (fun _ => 1) d (fun _ => one_ne_zero) (fun _ => one_ne_zero)
  let a := hx.lift
  let b := ht.lift
  have h₀ : ∀ t, t ∈ Subfield.closure (Set.range i ∪ x '' S) →
      ∃ z, a z = t ∧ b z = t := by
    intro t h
    induction h using Subfield.closure_induction with
    | mem t h =>
      rcases h with ⟨t, rfl⟩ | ⟨l, hl, rfl⟩
      · exact ⟨_, hx.lift_coeff t, ht.lift_coeff t⟩
      · have hn : l ≠ j := fun e => hj (e ▸ hl)
        exact ⟨_, hx.lift_letter l, (ht.lift_letter l).trans (by simp [d, hn])⟩
    | one => exact ⟨1, map_one a, map_one b⟩
    | add t u _ _ h h' =>
      obtain ⟨t, rfl, ht⟩ := h
      obtain ⟨u, rfl, hu⟩ := h'
      exact ⟨_, map_add a t u, by rw [map_add, ht, hu]⟩
    | mul t u _ _ h h' =>
      obtain ⟨t, rfl, ht⟩ := h
      obtain ⟨u, rfl, hu⟩ := h'
      exact ⟨_, map_mul a t u, by rw [map_mul, ht, hu]⟩
    | neg t _ h =>
      obtain ⟨t, rfl, ht⟩ := h
      exact ⟨_, map_neg a t, by rw [map_neg, ht]⟩
    | inv t _ h =>
      obtain ⟨t, rfl, ht⟩ := h
      exact ⟨_, map_inv₀ a t, by rw [map_inv₀, ht]⟩
  obtain ⟨z, hz, hz'⟩ := h₀ _ he
  have hze : z = freeVar k A ι j := a.toRingHom.injective (hz.trans (hx.lift_letter j).symm)
  rw [hze] at hz'
  have := (ht.lift_letter j).symm.trans hz'
  simp [d] at this

namespace FreeAction

variable (k G A ι : Type*) [Field k] [Group G] [Infinite G] [Nonempty ι]
  [DivisionRing A] [Algebra k A] [MulSemiringAction G A] [SMulCommClass G k A]

attribute [local instance] firstShift action

/-- Every nonidentity left shift of a nonempty family is outer when
the group is infinite. No hypothesis about the coefficient action is needed
beyond its being over k. -/
theorem outer : OuterAction G (FreeField k A (G × ι)) := by
  classical
  let x := freeVar k A (G × ι)
  let a := freeCoeff k A (G × ι)
  intro g hg
  rintro ⟨u, _, hu⟩
  obtain ⟨S, hs, hS⟩ := finite_support (X := Set.range a) (t := x) (x := u)
    (by change u ∈ letterField a x; rw [freeVar_generates]; exact Subfield.mem_top _)
  obtain ⟨l, hl⟩ := (hs.image Prod.fst).exists_notMem
  obtain ⟨b⟩ := ‹Nonempty ι›
  let p := (g⁻¹*l, b)
  let q := (l, b)
  have he : x q = u * x p * u⁻¹ := by
    rw [← hu]
    have h := smul_var k G A (G × ι) g p
    have hq : g • p = q := Prod.ext (mul_inv_cancel_left g _) rfl
    rwa [hq, eq_comm] at h
  have hn : q ∉ insert p S := by
    rintro (e | h)
    · have hq : l = g⁻¹ * l := congrArg Prod.fst e
      exact hg (inv_eq_one.mp (mul_right_cancel (hq.symm.trans (one_mul _).symm)))
    · exact hl ⟨q, h, rfl⟩
  have hs' := Subfield.closure_mono (Set.union_subset_union_right (Set.range a)
    (Set.image_mono (f := x) (Set.subset_insert p S))) hS
  apply (freeVar_free k A _).fresh hn
  change x q ∈ _
  rw [he]
  exact mul_mem (mul_mem hs' (Subfield.subset_closure (Or.inr ⟨p, Set.mem_insert _ _, rfl⟩)))
    (inv_mem hs')

end FreeAction
end FreeCenter
