module

public import FreeCenter.Hughes.Universal
public import FreeCenter.CoeffTest

/-! The free nonabelian analogue of change of coefficients,
`rem:L537`, in the notation of `lem:coeff`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


open SkewGroup

section Free

variable (A G : Type*) [DivisionRing A] [Group G] [IsFreeGroup G] [MulSemiringAction G A]

def model : Fraction (SkewMonoidAlgebra A G) := rankSplit.fraction

/-- Universal skew group fractions in the universe of the skew ring. -/
def FieldOf := (model A G).D

instance : DivisionRing (FieldOf A G) := (model A G).ring

def ofRing : SkewMonoidAlgebra A G →+* FieldOf A G := (model A G).of

theorem full : FullFraction (ofRing A G) := (model A G).full

theorem hughes : HughesFree (ofRing A G) := universal_hughes (full A G)

variable (k : Type*) [Field k] [Algebra k A] [SMulCommClass G k A]

instance : Algebra k (FieldOf A G) :=
  SkewGroup.algebra (ofRing A G) (full A G).generates (k := k)
    (fun g c => smul_algebraMap g c)

def coeffHom : A →ₐ[k] FieldOf A G where
  toRingHom := constants (ofRing A G)
  commutes' _ := rfl

end Free

variable {k G A B : Type*} [Field k] [Group G] [IsFreeGroup G]
  [DivisionRing A] [DivisionRing B] [Algebra k A] [Algebra k B]
  [MulSemiringAction G A] [MulSemiringAction G B] [SMulCommClass G k A] [SMulCommClass G k B]

theorem extend_unique (i : A →+* B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a) :
    ∃! j : FieldOf A G →+* FieldOf B G, j.comp (ofRing A G) =
      (ofRing B G).comp (extendMap i hi) :=
  ((full A G).extension_iff _).mpr (restriction (full B G) i hi).1

def extend (i : A →ₐ[k] B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a) :
    FieldOf A G →ₐ[k] FieldOf B G where
  toRingHom := (extend_unique i.toRingHom hi).exists.choose
  commutes' t := by
    have he := DFunLike.congr_fun (extend_unique i.toRingHom hi).exists.choose_spec
      (SkewMonoidAlgebra.single 1 (algebraMap k A t))
    rw [RingHom.comp_apply,RingHom.comp_apply,extend_single,
      show i.toRingHom (algebraMap k A t) = _ from i.commutes t] at he
    exact he

theorem extend_apply (i : A →ₐ[k] B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a)
    (x : SkewMonoidAlgebra A G) :
    extend i hi (ofRing A G x) = ofRing B G (extendMap i.toRingHom hi x) :=
  DFunLike.congr_fun (extend_unique i.toRingHom hi).exists.choose_spec x

theorem extend_constants (i : A →ₐ[k] B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a)
    (x : A) : extend i hi (coeffHom A G k x) = coeffHom B G k (i x) := by
  change extend i hi (ofRing A G (SkewMonoidAlgebra.single 1 x)) = _
  rw [extend_apply,extend_single]
  rfl

theorem extend_shifts (i : A →ₐ[k] B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a)
    (g : G) : extend i hi (shifts (ofRing A G) g) = shifts (ofRing B G) g := by
  rw [shift_apply,extend_apply,extend_single,map_one,shift_apply]

theorem change_coeff {ι : Type*} (i : A →ₐ[k] B)
    (hi : ∀ g : G, ∀ a, i (g • a) = g • i a) (x : G × ι → B)
    (hx : FreeLetters i x) (hb : letterField i x = ⊤)
    (hs : ∀ g : G, ∀ p : G × ι, g • x p = x (g*p.1, p.2)) :
    FreeLetters (extend i hi) (fun l => coeffHom B G k (x (1,l))) := by
  let H : CoeffData k A G ι B (FieldOf A G) (FieldOf B G) :=
    { a := i
      x := x
      free := hx
      gen := hb
      stable := fun g a => ⟨_,(hi g a).symm⟩
      shift := hs
      i := coeffHom A G k
      u := shifts (ofRing A G)
      genK := generate_of_skew _ (full A G).generates
      j := extend i hi
      l := coeffHom B G k
      agree := fun a => (extend_constants i hi a).symm
      r := ofRing B G
      inj := (full B G).injective
      coeff := fun _ => rfl
      group := fun g => Units.ext (extend_shifts i hi g).symm }
  exact H.of_full (full B G).inverts

section Canonical

variable (k A G ι : Type*) [Field k] [DivisionRing A] [Algebra k A] [Group G]
  [IsFreeGroup G] [MulSemiringAction G A] [SMulCommClass G k A]

attribute [local instance] firstShift FreeAction.action FreeAction.smulComm

/-- `rem:L537`, in all ranks. The action on the free letters is
the left shift of the first index. The extension fixes group units
and agrees on A by the two preceding compatibility theorems. -/
theorem free_group :
    FreeLetters (extend (freeCoeff k A (G × ι))
      (fun (g : G) a => (FreeAction.smul_coeff k G A (G × ι) g a).symm))
      (fun l => coeffHom (FreeField k A (G × ι)) G k (freeVar k A (G × ι) (1,l))) :=
  change_coeff _ _ _ (freeVar_free k A _) (freeVar_generates k A _)
    (fun g p => FreeAction.smul_var k G A _ g p)

end Canonical
end Hughes
end
end FreeCenter
