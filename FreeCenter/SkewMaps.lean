module

public import FreeCenter.OreField
public import FreeCenter.FreeStages

/-! Skew group ring maps and scalar structures for `aux:fractions`
and `lem:coeff`. -/

@[expose] public section

namespace FreeCenter.SkewGroup

open SkewMonoidAlgebra

variable {k G A B D : Type*} [Field k] [DivisionRing A] [DivisionRing B] [DivisionRing D]

/-- Every group element fixes the base field pointwise. -/
def Fixes (k G A : Type*) [Field k] [Group G] [DivisionRing A]
    [Algebra k A] [MulSemiringAction G A] : Prop :=
  ∀ (g : G) (c : k), g • algebraMap k A c = algebraMap k A c

noncomputable section Basic

variable [Group G] [MulSemiringAction G A] [MulSemiringAction G B]

/-- Universal skew substitution without a commutative base. -/
def substitute (i : A →+* D) (u : G →* Dˣ) (hu : ∀ g a, i (g • a) = ad (u g) (i a)) :
    SkewMonoidAlgebra A G →+* D :=
  liftNCRingHom i ((Units.coeHom D).comp u) (fun {x y} => ((ad_eq_iff _ _ _).mp (hu y x).symm).symm)

theorem substitute_single (i : A →+* D) (u : G →* Dˣ)
    (hu : ∀ g a, i (g • a) = ad (u g) (i a)) (g : G) (x : A) :
    substitute i u hu (single g x) = i x * u g := liftNC_single i.toAddMonoidHom _ _ _

/-- Embedding of skew rings induced by an equivariant coefficient embedding. -/
def extendMap (i : A →+* B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a) :
    SkewMonoidAlgebra A G →+* SkewMonoidAlgebra B G :=
  liftNCRingHom (singleOneRingHom.comp i) (SkewMonoidAlgebra.of B G) (by
    intro x g
    change single 1 (i (g • x)) * single g 1 = single g 1 * single 1 (i x)
    rw [single_mul_single, single_mul_single, one_mul, mul_one, one_smul, mul_one, one_mul, hi])

@[simp] theorem extend_single (i : A →+* B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a)
    (g : G) (x : A) : extendMap i hi (single g x) = single g (i x) := by
  have he : extendMap i hi (single g x) = single 1 (i x) * single g 1 :=
    liftNC_single (singleOneRingHom.comp i).toAddMonoidHom (SkewMonoidAlgebra.of B G) _ _
  rw [he, single_mul_single, one_mul, one_smul, mul_one]

theorem extend_coeff (i : A →+* B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a)
    (x : SkewMonoidAlgebra A G) (g : G) : (extendMap i hi x).coeff g = i (x.coeff g) := by
  classical
  induction x using SkewMonoidAlgebra.induction_on' with
  | single a r =>
    rw [extend_single, coeff_single_apply, coeff_single_apply]
    split <;> simp
  | add x y hx hy =>
    rw [map_add, coeff_add, coeff_add, add_apply, add_apply, hx, hy, map_add]

theorem extend_injective (i : A →+* B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a) :
    Function.Injective (extendMap i hi) := by
  intro x y he
  apply SkewMonoidAlgebra.ext
  intro g
  apply i.injective
  rw [← extend_coeff i hi, ← extend_coeff i hi, he]

variable (f : SkewMonoidAlgebra A G →+* D)

/-- The coefficient and group maps determined by any representation. -/
def constants : A →+* D := f.comp singleOneRingHom

def shifts : G →* Dˣ := (f.toMonoidHom.comp (SkewMonoidAlgebra.of A G)).toHomUnits

theorem shift_apply (g : G) : (shifts f g : D) = f (single g 1) := rfl
theorem constants_apply (a : A) : constants f a = f (single 1 a) := rfl

theorem single_image (g : G) (x : A) :
    f (single g x) = constants f x * shifts f g := by
  rw [shift_apply, constants_apply, ← map_mul, single_mul_single, one_mul, one_smul, mul_one]

theorem shift_action (g : G) (x : A) :
    constants f (g • x) = ad (shifts f g) (constants f x) := by
  rw [eq_comm, ad_eq_iff, shift_apply, constants_apply, constants_apply, ← map_mul,
    ← map_mul, single_mul_single, single_mul_single, one_mul, mul_one, one_mul, one_smul, mul_one]

theorem generate_of_skew (hf : Subfield.closure (Set.range f) = ⊤) :
    Subfield.closure (Set.range (constants f) ∪ Set.range fun g => (shifts f g : D)) = ⊤ := by
  apply top_unique
  rw [← hf, Subfield.closure_le]
  rintro _ ⟨x, rfl⟩
  induction x using SkewMonoidAlgebra.induction_on' with
  | single g a =>
    rw [single_image]
    exact mul_mem (Subfield.subset_closure (Or.inl ⟨a, rfl⟩))
      (Subfield.subset_closure (Or.inr ⟨g, rfl⟩))
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

variable [Algebra k A]

theorem constants_central (hf : Subfield.closure (Set.range f) = ⊤) (hk : Fixes k G A)
    (c : k) (x : D) : constants f (algebraMap k A c) * x = x * constants f (algebraMap k A c) := by
  let a := constants f (algebraMap k A c)
  have he : Subfield.closure (Set.range (constants f) ∪ Set.range fun g => (shifts f g : D)) ≤
      centralizer {a} := by
    apply Subfield.closure_le.mpr
    rintro _ (⟨b, rfl⟩ | ⟨g, rfl⟩)
    · apply mem_centralizer.mpr
      rintro _ rfl
      unfold a
      rw [← map_mul, Algebra.commutes, map_mul]
    · apply mem_centralizer.mpr
      rintro _ rfl
      exact ((ad_eq_iff _ _ _).mp ((shift_action f g _).symm.trans (congrArg _ (hk g c)))).symm
  rw [generate_of_skew f hf] at he
  exact mem_centralizer.mp (he (Subfield.mem_top x)) a rfl

@[instance_reducible] def algebra (hf : Subfield.closure (Set.range f) = ⊤)
    (hk : Fixes k G A) : Algebra k D :=
  ((constants f).comp (algebraMap k A)).toAlgebra' (constants_central f hf hk)

end Basic

section Fractions

open scoped nonZeroDivisors

variable (A G : Type*) [DivisionRing A] [CommGroup G] [UniqueProds G] [MulSemiringAction G A]

attribute [local instance] oreSet

/-- The actual skew group division ring of fractions in `aux:fractions`. -/
def FieldOf := Ore.FieldOf (SkewMonoidAlgebra A G)

noncomputable instance : DivisionRing (FieldOf A G) :=
  inferInstanceAs (DivisionRing (Ore.FieldOf (SkewMonoidAlgebra A G)))

noncomputable def inclusion : SkewMonoidAlgebra A G →+* FieldOf A G := Ore.of _

theorem fractions : LeftFractions (inclusion A G) := Ore.fractions _

noncomputable instance [Algebra k A] [SMulCommClass G k A] : Algebra k (FieldOf A G) :=
  algebra (inclusion A G) (fractions A G).generate (k := k)
    (fun g c => smul_algebraMap g c)

end Fractions
end FreeCenter.SkewGroup
