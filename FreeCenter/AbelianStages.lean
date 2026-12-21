module

public import FreeCenter.CosetIndependence

/-! Skew Laurent adjunction over finite parts of a free abelian basis
(`aux:fractions`, lines 523–524). -/

@[expose] public section

namespace FreeCenter.SkewGroup

variable {A D k G ι : Type*} [DivisionRing A] [DivisionRing D] [Field k]

/-- Compatibility of the action with k is exactly centrality of the
k-image in the generated skew fraction ring. -/
theorem fixes_iff [Group G] [MulSemiringAction G A] [Algebra k A]
    (f : SkewMonoidAlgebra A G →+* D) (hf : Subfield.closure (Set.range f) = ⊤) :
    Fixes k G A ↔ CentralOver k (constants f) := by
  refine ⟨constants_central f hf, fun h g c => ?_⟩
  apply (constants f).injective
  rw [shift_action, ad_eq_iff]
  exact (h c _).symm

variable [CommGroup G] [MulSemiringAction G A]

theorem normalize_piece (f : SkewMonoidAlgebra A G →+* D) (s : Set G) (g : G) :
    ∀ x ∈ piece f s, ad (shifts f g) x ∈ piece f s := by
  have he : piece f s ≤ (piece f s).comap (ad (shifts f g)).toRingHom := by
    apply Subfield.closure_le.mpr
    rintro _ (⟨a, rfl⟩ | ⟨h, hh, rfl⟩)
    · change ad _ (constants f a) ∈ piece f s
      rw [← shift_action]
      exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
    · change ad (shifts f g) (shifts f h : D) ∈ piece f s
      have hc : Commute (shifts f g) (shifts f h) := by
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm g]
      rw [ad_unit, MulAut.conj_apply, hc.mul_inv_cancel]
      exact Subfield.subset_closure (Or.inr ⟨_, hh, rfl⟩)
  exact fun _ hx => he hx

variable (b : Module.Basis ι ℤ (Additive G))

noncomputable def generator (l : ι) : G := (b l).toMul

theorem basis_generates : Subgroup.closure (Set.range (generator b)) = ⊤ := by
  let H := Subgroup.closure (Set.range (generator b))
  have he : Submodule.span ℤ (Set.range b) ≤ H.toAddSubgroup.toIntSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    change generator b l ∈ H
    exact Subgroup.subset_closure (show generator b l ∈ Set.range (generator b) from ⟨l, rfl⟩)
  rw [b.span_eq] at he
  exact top_unique fun g _ => he (Submodule.mem_top (x := Additive.ofMul g))

theorem basis_fresh {s : Set ι} {l : ι} (hl : l ∉ s) (z : ℤ)
    (hz : generator b l ^ z ∈ Subgroup.closure (generator b '' s)) : z = 0 := by
  let p := AddMonoidHom.toMultiplicativeRight (b.coord l).toAddMonoidHom
  have he : Subgroup.closure (generator b '' s) ≤ p.ker := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a, ha, rfl⟩
    change b.coord l (b a) = 0
    rw [b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne]
    exact fun h => hl (h.symm ▸ ha)
  have hc : p (generator b l ^ z) = 1 := he hz
  rw [map_zpow] at hc
  change z • b.coord l (b l) = (0 : ℤ) at hc
  rwa [b.coord_apply, b.repr_self, Finsupp.single_eq_same, Int.zsmul_eq_mul, mul_one] at hc

variable [UniqueProds G]

/-- Each new generator contributes a genuine Laurent variable. No
nontrivial left linear combination of its integer powers over the
previous division ring vanishes. -/
theorem stage_independent (f : SkewMonoidAlgebra A G →+* D) (hf : Function.Injective f)
    {s : Set ι} {l : ι} (hl : l ∉ s) (t : Finset ℤ) (v : ℤ → D)
    (hv : ∀ j ∈ t, v j ∈ piece f (generator b '' s))
    (he : ∑ j ∈ t, v j * (shifts f (generator b l) : D) ^ j = 0) :
    ∀ j ∈ t, v j = 0 := by
  apply laurent_independence f hf _ _ (basis_fresh b hl) t v _ he
  rwa [piece_closure]

/-- The actual skew fraction field is the union of the finite stages. -/
theorem finite_stages (A : Type*) [DivisionRing A] [MulSemiringAction G A]
    (x : FieldOf A G) : ∃ s : Finset ι, x ∈ piece (inclusion A G) (generator b '' (s : Set ι)) :=
  union_finite _ (fractions A G).generate _ (basis_generates b) x

end FreeCenter.SkewGroup
