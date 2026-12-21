module

public import FreeCenter.IndependentShifts

/-! Skew fractions acting in a larger ambient division ring. This
applies `lem:coeff` to the orbit subfamily in `lem:params`, step 2. -/

@[expose] public section

namespace FreeCenter.SkewGroup

open SkewMonoidAlgebra

noncomputable section

variable {k A B D G ι : Type*} [Field k] [DivisionRing A] [DivisionRing B] [DivisionRing D]
  [Algebra k A] [Algebra k B] [Algebra k D] [CommGroup G] [UniqueProds G]
  [MulSemiringAction G A] [SMulCommClass G k A]

attribute [local instance] oreSet

/-- Extend a faithful skew representation to its Ore field. -/
theorem evaluate (a : A →ₐ[k] D) (u : G →* Dˣ)
    (hu : ∀ g t, a (g • t) = ad (u g) (a t)) (hi : IndependentUnits a.toRingHom u) :
    ∃ j : FieldOf A G →ₐ[k] D, (∀ t, j (coeffHom k A G t) = a t) ∧
      ∀ g, j (shifts (inclusion A G) g) = (u g : D) := by
  let f := substitute a.toRingHom u hu
  have hf : Function.Injective f := substitute_injective _ _ hu hi
  let j : FieldOf A G →+* D := Ore.lift f hf
  have hj (g : G) (t : A) : j (inclusion A G (single g t)) = a t * (u g : D) :=
    (Ore.lift_apply _ hf _).trans (substitute_single _ _ hu _ _)
  have he (t : A) : j (coeffHom k A G t) = a t := by
    rw [coeffHom_apply, hj, map_one, Units.val_one, mul_one]
  have hc (c : k) : j (algebraMap k (FieldOf A G) c) = algebraMap k D c := by
    rw [← (coeffHom k A G).commutes, he, a.commutes]
  refine ⟨{ toRingHom := j, commutes' := hc }, he, fun g => ?_⟩
  exact (hj g 1).trans (by rw [map_one, one_mul])

/-- An automorphism commuting with the action extends over the
fractions while fixing each group element. -/
theorem automorphism (ρ : A ≃ₐ[k] A) (he : ∀ (g : G) a, ρ (g • a) = g • ρ a) :
    ∃ f : FieldOf A G ≃ₐ[k] FieldOf A G,
      (∀ a, f (coeffHom k A G a) = coeffHom k A G (ρ a)) ∧
      ∀ g, f (shifts (inclusion A G) g) = shifts (inclusion A G) g := by
  let f := extend ρ.toAlgHom he
  have hf (a) : f (coeffHom k A G a) = coeffHom k A G (ρ a) := extend_constants _ he _
  have hf' (g) : f (shifts (inclusion A G) g) = shifts (inclusion A G) g := extend_shifts _ he _
  have hs : f.toRingHom.fieldRange = ⊤ := by
    apply top_unique
    rw [← generate_of_skew _ (fractions A G).generate]
    apply Subfield.closure_le.mpr
    rintro _ (⟨a, rfl⟩ | ⟨g, rfl⟩)
    · obtain ⟨b, rfl⟩ := ρ.surjective a
      exact RingHom.mem_fieldRange.mpr ⟨_, hf b⟩
    exact RingHom.mem_fieldRange.mpr ⟨_, hf' g⟩
  exact ⟨AlgEquiv.ofBijective f ⟨f.toRingHom.injective, RingHom.fieldRange_eq_top_iff.mp hs⟩,
    hf, hf'⟩

/-- Restrict `lem:coeff` to the free family and its shifts inside an
arbitrary larger coefficient ring B. The only required independence is
that of the group units over B. -/
theorem orbit_coeff (a : A →ₐ[k] B) (b : B →ₐ[k] D) (u : G →* Dˣ)
    (hu : ∀ g t, b (a (g • t)) = ad (u g) (b (a t))) (hi : IndependentUnits b.toRingHom u)
    (x : G × ι → B) (hx : FreeLetters a x)
    (hs : ∀ g p, b (x (g*p.1, p.2)) = ad (u g) (b (x p))) :
    ∃ j : FieldOf A G →ₐ[k] D, (∀ t, j (coeffHom k A G t) = b (a t)) ∧
      (∀ g, j (shifts (inclusion A G) g) = (u g : D)) ∧
      FreeLetters j (fun l => b (x (1,l))) := by
  let _ := firstShift G ι
  let _ := FreeAction.action k G A (G × ι)
  have := FreeAction.smulComm k G A (G × ι)
  let c := freeCoeff k A (G × ι)
  let z := freeVar k A (G × ι)
  let l := b.comp hx.lift
  have hl (g : G) : ∀ t, l (g • t) = ad (u g) (l t) := by
    let r := l.toRingHom.comp (MulSemiringAction.toRingHom G _ g)
    let s := (ad (u g)).toRingHom.comp l.toRingHom
    suffices he : r = s from DFunLike.congr_fun he
    apply freeField_hom_ext
    · intro t
      change b (hx.lift (g • freeCoeff _ _ _ t)) = ad _ (b (hx.lift _))
      rw [FreeAction.smul_coeff, hx.lift_coeff, hx.lift_coeff, hu]
    · intro t
      change b (hx.lift (g • freeVar _ _ _ t)) = ad _ (b (hx.lift _))
      rw [FreeAction.smul_var, hx.lift_letter, hx.lift_letter]
      exact hs _ _
  obtain ⟨j, hj, hu'⟩ := evaluate l u hl (hi.restrict hx.lift.toRingHom)
  have h := shifted_free k A G ι
  let he := fun (g : G) t => (FreeAction.smul_coeff k G A (G × ι) g t).symm
  let e := extend c he
  refine ⟨j.comp e, ?_, ?_, ?_⟩
  · intro t
    rw [AlgHom.comp_apply, show e _ = _ from extend_constants c he t, hj]
    exact congrArg b (hx.lift_coeff t)
  · intro g
    rw [AlgHom.comp_apply, show e _ = _ from extend_shifts c he g, hu']
  · have hh := (freeLetters_map_iff j _ _).mpr h
    have hz : j ∘ (fun r => coeffHom k (FreeField k A (G × ι)) G (z (1,r))) =
        fun r => b (x (1,r)) := funext fun r => (hj _).trans (congrArg b (hx.lift_letter _))
    exact hz ▸ hh

end
end FreeCenter.SkewGroup
