module

public import FreeCenter.CoeffTest

/-! Change of coefficients for shifts (`lem:coeff`, lines 516–535).
The proof uses the actual Ore fraction objects for any commutative
acting group with unique products, including free abelian groups. -/

@[expose] public section

namespace FreeCenter.SkewGroup

open SkewMonoidAlgebra

noncomputable section

variable {k G A B : Type*} [Field k] [CommGroup G] [UniqueProds G]
  [DivisionRing A] [DivisionRing B] [Algebra k A] [Algebra k B]
  [MulSemiringAction G A] [MulSemiringAction G B] [SMulCommClass G k A] [SMulCommClass G k B]

attribute [local instance] oreSet

/-- The coefficient embedding into the skew field of fractions. -/
def coeffHom (k A G : Type*) [Field k] [DivisionRing A] [Algebra k A] [CommGroup G]
    [UniqueProds G] [MulSemiringAction G A] [SMulCommClass G k A] :
    A →ₐ[k] FieldOf A G where
  toRingHom := constants (inclusion A G)
  commutes' _ := rfl

theorem coeffHom_apply (x : A) :
    coeffHom k A G x = inclusion A G (single 1 x) := rfl

/-- Extend an equivariant coefficient embedding over fractions. -/
def extend (i : A →ₐ[k] B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a) :
    FieldOf A G →ₐ[k] FieldOf B G :=
  let m := (inclusion B G).comp (extendMap i.toRingHom hi)
  let hm := (fractions B G).injective.comp (extend_injective i.toRingHom hi)
  let f : FieldOf A G →+* FieldOf B G := Ore.lift m hm
  { toRingHom := f
    commutes' t := by
      change f (inclusion A G (single 1 (algebraMap k A t))) =
        inclusion B G (single 1 (algebraMap k B t))
      have he (z) : f (inclusion A G z) = m z := Ore.lift_apply _ hm _
      rw [he, show m _ = _ from RingHom.comp_apply _ _ _, extend_single]
      exact congrArg (fun z => inclusion B G (single 1 z)) (i.commutes t) }

theorem extend_apply (i : A →ₐ[k] B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a)
    (z : SkewMonoidAlgebra A G) :
    extend i hi (inclusion A G z) = inclusion B G (extendMap i.toRingHom hi z) :=
  Ore.lift_apply ((inclusion B G).comp (extendMap i.toRingHom hi)) ((fractions B G).injective.comp (extend_injective i.toRingHom hi)) _

theorem extend_constants (i : A →ₐ[k] B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a)
    (x : A) : extend i hi (coeffHom k A G x) = coeffHom k B G (i x) := by
  rw [coeffHom_apply, extend_apply, extend_single, coeffHom_apply]
  rfl

theorem extend_shifts (i : A →ₐ[k] B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a)
    (g : G) : extend i hi (shifts (inclusion A G) g) = shifts (inclusion B G) g := by
  rw [shift_apply, extend_apply, extend_single, map_one, shift_apply]

/-- Freeness over the skew fractions in any generated realization of
the original free field. -/
theorem change_coeff {ι : Type*} (i : A →ₐ[k] B)
    (hi : ∀ g : G, ∀ a, i (g • a) = g • i a) (x : G × ι → B)
    (hx : FreeLetters i x) (hb : letterField i x = ⊤)
    (hs : ∀ g : G, ∀ p : G × ι, g • x p = x (g*p.1, p.2)) :
    FreeLetters (extend i hi) (fun l => coeffHom k B G (x (1,l))) := by
  let H : CoeffData k A G ι B (FieldOf A G) (FieldOf B G) :=
    { a := i
      x := x
      free := hx
      gen := hb
      stable := fun g a => ⟨_, (hi g a).symm⟩
      shift := hs
      i := coeffHom k A G
      u := shifts (inclusion A G)
      genK := generate_of_skew _ (fractions A G).generate
      j := extend i hi
      l := coeffHom k B G
      agree := fun a => (extend_constants i hi a).symm
      r := inclusion B G
      inj := (fractions B G).injective
      coeff := fun _ => rfl
      group := fun g => Units.ext (extend_shifts i hi g).symm }
  exact H.of_lift fun f hf => ⟨Ore.lift f hf, Ore.lift_apply _ _⟩

section Canonical

variable (k A G ι : Type*) [Field k] [DivisionRing A] [Algebra k A] [CommGroup G]
  [UniqueProds G] [MulSemiringAction G A] [SMulCommClass G k A]

attribute [local instance] firstShift FreeAction.action FreeAction.smulComm

/-- The literal `lem:coeff` on F_A(X), with the left shift on the
first index and the constructed embedding of K₀. -/
theorem shifted_free :
    FreeLetters (extend (freeCoeff k A (G × ι))
      (fun (g : G) a => (FreeAction.smul_coeff k G A (G × ι) g a).symm))
      (fun l => coeffHom k (FreeField k A (G × ι)) G (freeVar k A (G × ι) (1,l))) :=
  change_coeff _ _ _ (freeVar_free k A _) (freeVar_generates k A _)
    (fun g p => FreeAction.smul_var k G A _ g p)

end Canonical
theorem uniqueProds_of_free (G : Type*) [CommGroup G] [Module.Free ℤ (Additive G)] :
    UniqueProds G := by
  let e := AddEquiv.toMultiplicativeRight (Module.Free.chooseBasis ℤ (Additive G)).repr.toAddEquiv
  exact UniqueProds.of_injective_mulHom e.toMulHom e.injective inferInstance

section FreeAbelian

variable (k A G ι : Type*) [Field k] [DivisionRing A] [Algebra k A] [CommGroup G]
  [Module.Free ℤ (Additive G)] [MulSemiringAction G A] [SMulCommClass G k A]

attribute [local instance] firstShift FreeAction.action FreeAction.smulComm

/-- All free abelian groups, with no bound on rank. The action is over
the base field as required for central k in the skew fraction ring. -/
theorem free_abelian :
    let _ := uniqueProds_of_free G
    FreeLetters (extend (freeCoeff k A (G × ι))
      (fun (g : G) a => (FreeAction.smul_coeff k G A (G × ι) g a).symm))
      (fun l => coeffHom k (FreeField k A (G × ι)) G (freeVar k A (G × ι) (1,l))) := by
  let _ := uniqueProds_of_free G
  exact shifted_free k A G ι

end FreeAbelian

end
end FreeCenter.SkewGroup
