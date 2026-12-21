module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.GroupTheory.Perm.Finite

/-! Simultaneous separation of a finite set of free group words in a
finite group (`lem:params`, lines 602–605). -/

@[expose] public section

namespace FreeCenter

universe u

namespace FiniteShift

variable {α : Type u}

private theorem perm_on {G : Type*} [Group G] {T : Set G} (ht : T.Finite) (a : G) :
    ∃ p : Equiv.Perm T, ∀ x : T, a * x.val ∈ T → (p x).val = a * x.val := by
  classical
  let e : {x : T // a * x.val ∈ T} ≃ {x : T // a⁻¹ * x.val ∈ T} :=
    { toFun := fun x => ⟨⟨a * x.val.val, x.prop⟩, by
        change a⁻¹ * (a * x.val.val) ∈ T; rw [inv_mul_cancel_left]; exact x.val.prop⟩
      invFun := fun x => ⟨⟨a⁻¹ * x.val.val, x.prop⟩, by
        change a * (a⁻¹ * x.val.val) ∈ T; rw [mul_inv_cancel_left]; exact x.val.prop⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext (inv_mul_cancel_left _ _))
      right_inv := fun _ => Subtype.ext (Subtype.ext (mul_inv_cancel_left _ _)) }
  have := ht.to_subtype
  exact ⟨e.extendSubtype, fun x hx => by rw [e.extendSubtype_apply_of_mem x hx]; rfl⟩

/-- It suffices to realize finitely many edges of the left Cayley action
to evaluate a given word starting at a given vertex. -/
private theorem path (w y : FreeGroup α) :
    ∃ S : Set (FreeGroup α), S.Finite ∧ y ∈ S ∧ w*y ∈ S ∧
      ∀ (T : Set (FreeGroup α)), S ⊆ T → ∀ f : α → Equiv.Perm T,
        (∀ a (z : T), FreeGroup.of a * z.val ∈ T → (f a z).val = FreeGroup.of a * z.val) →
        ∀ x : T, x.val = y → (FreeGroup.lift f w x).val = w*y := by
  induction w using FreeGroup.induction_on generalizing y with
  | one =>
    refine ⟨{y}, Set.finite_singleton _, rfl, by simp, ?_⟩
    intro T _ f _ x hx
    rw [map_one, one_mul]; exact hx
  | of a =>
    refine ⟨{y, FreeGroup.of a*y}, by simp, by simp, by simp, ?_⟩
    intro T h f hf x hx
    rw [FreeGroup.lift_apply_of, hf _ _ (by rw [hx]; exact h (by simp)), hx]
  | inv_of a ih =>
    obtain ⟨S, hs, hy, he, hh⟩ := ih ((FreeGroup.of a)⁻¹*y)
    rw [mul_inv_cancel_left] at he
    refine ⟨S, hs, he, hy, ?_⟩
    intro T h f hf x hx
    let z : T := ⟨_, h hy⟩
    have hz : FreeGroup.lift f (FreeGroup.of a) z = x := by
      apply Subtype.ext
      rw [hh T h f hf z rfl, mul_inv_cancel_left, hx]
    rw [map_inv, ← hz]
    exact congrArg Subtype.val ((FreeGroup.lift f (FreeGroup.of a)).symm_apply_apply z)
  | mul u v hu hv =>
    obtain ⟨S, hs, hy, hvy, h⟩ := hv y
    obtain ⟨S', hs', _, huy, h'⟩ := hu (v*y)
    refine ⟨S ∪ S', hs.union hs', Or.inl hy, by rw [mul_assoc]; exact Or.inr huy, ?_⟩
    intro T hT f hf x hx
    rw [map_mul, Equiv.Perm.mul_apply, mul_assoc]
    exact h' T (Set.subset_union_right.trans hT) f hf _
      (h T (Set.subset_union_left.trans hT) f hf x hx)

/-- The finite quotient input in `lem:params`. The finite group is the
image of the simultaneous finite permutation representation. -/
theorem quotient (S : Set (FreeGroup α)) (hs : S.Finite) :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (f : FreeGroup α →* G),
      Function.Surjective f ∧ Set.InjOn f S := by
  classical
  choose t ht h₀ h₁ hpath using fun w : FreeGroup α => path w 1
  let T := insert (1 : FreeGroup α) (⋃ w ∈ S, t w)
  have hT : T.Finite := (hs.biUnion (fun w _ => ht w)).insert _
  have := hT.to_subtype
  choose f hf using fun a : α => perm_on hT (FreeGroup.of a)
  let x : T := ⟨1, Set.mem_insert _ _⟩
  let p := FreeGroup.lift f
  have he (w) (hw : w ∈ S) : (p w x).val = w := by
    have hh : t w ⊆ T := (Set.subset_biUnion_of_mem hw).trans (Set.subset_insert _ _)
    exact (hpath w T hh f hf _ rfl).trans (mul_one w)
  refine ⟨p.range, inferInstance, Fintype.ofFinite _, p.rangeRestrict, p.rangeRestrict_surjective,
    ?_⟩
  intro u hu v hv e
  have hp : p u = p v := congrArg Subtype.val e
  exact (he _ hu).symm.trans ((congrArg (fun q : Equiv.Perm T => (q x).val) hp).trans (he _ hv))

end FiniteShift
end FreeCenter
