module

public import FreeCenter.Hughes.Result
public import FreeCenter.AbelianStages
public import FreeCenter.ChangeCoeff

/-! The ground field of the shift lemma. In the statements of
`lem:coeff` and `rem:L537` no choice of action on a separate k
is needed. The fixed part of the center works for *any* action.
For a specified common central k the compatibility condition follows
from centrality in the skew fractions alone. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace SkewGroup

section Group

variable (A G : Type*) [DivisionRing A] [Group G] [MulSemiringAction G A]

/-- Largest subfield of the coefficient center fixed pointwise. -/
def scalarField : Subfield (Subring.center A) where
  carrier := {a | ∀ g : G, g • (a : A) = a}
  zero_mem' _ := smul_zero _
  one_mem' _ := smul_one _
  add_mem' {x y} hx hy g := (smul_add g (x : A) y).trans (congrArg₂ (· + ·) (hx g) (hy g))
  mul_mem' {x y} hx hy g := (smul_mul' g (x : A) y).trans (congrArg₂ (· * ·) (hx g) (hy g))
  neg_mem' {x} hx g := (smul_neg g (x : A)).trans (congrArg Neg.neg (hx g))
  inv_mem' {x} hx g :=
    (map_inv₀ (MulSemiringAction.toRingHom G A g) (x : A)).trans (congrArg Inv.inv (hx g))

@[instance_reducible] def scalarAlgebra : Algebra (scalarField A G) A :=
  Algebra.compHom A (scalarField A G).subtype

attribute [local instance] scalarAlgebra

theorem scalar_fixed : Fixes (scalarField A G) G A := fun g x => x.prop g

theorem scalar_comm : SMulCommClass G (scalarField A G) A := (scalar_fixed A G).smulComm

/-- Explicit description in A. -/
theorem mem_scalars (x : A) :
    x ∈ (algebraMap (scalarField A G) A).fieldRange ↔
      x ∈ Subring.center A ∧ ∀ g : G, g • x = x := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.val.prop,fun g => a.prop g⟩
  rintro ⟨hx,hh⟩
  exact ⟨⟨⟨x,hx⟩,hh⟩,rfl⟩

theorem common_scalars (k : Type*) [Field k] [Algebra k A] {D : Type*} [DivisionRing D]
    (i : SkewMonoidAlgebra A G →+* D) (hi : Subfield.closure (Set.range i) = ⊤) :
    CentralOver k (constants i) ↔
    (algebraMap k A).fieldRange ≤ (algebraMap (scalarField A G) A).fieldRange := by
  rw [← fixes_iff i hi]
  constructor
  · rintro h _ ⟨a,rfl⟩
    exact (mem_scalars A G _).mpr ⟨Subring.mem_center_iff.mpr (fun x => (Algebra.commutes a x).symm),
      fun g => h g a⟩
  intro h g a
  exact ((mem_scalars A G _).mp (h ((algebraMap k A).mem_fieldRange_self a))).2 g

end Group

attribute [local instance] firstShift FreeAction.action FreeAction.smulComm

/-- The same freeness predicate as in the two shift statements,
with an explicitly central base. -/
def AbelianShift (k A G ι : Type*) [Field k] [DivisionRing A] [Algebra k A]
    [CommGroup G] [Module.Free ℤ (Additive G)] [MulSemiringAction G A] (h : Fixes k G A) :=
  let _ := h.smulComm
  let _ := uniqueProds_of_free G
  FreeLetters (extend (freeCoeff k A (G × ι))
    (fun (g : G) a => (FreeAction.smul_coeff k G A (G × ι) g a).symm))
    (fun l => coeffHom k (FreeField k A (G × ι)) G (freeVar k A (G × ι) (1,l)))

def FreeShift (k A G ι : Type*) [Field k] [DivisionRing A] [Algebra k A]
    [Group G] [IsFreeGroup G] [MulSemiringAction G A] (h : Fixes k G A) :=
  let _ := h.smulComm
  FreeLetters (Hughes.extend (freeCoeff k A (G × ι))
    (fun (g : G) a => (FreeAction.smul_coeff k G A (G × ι) g a).symm))
    (fun l => Hughes.coeffHom (FreeField k A (G × ι)) G k (freeVar k A (G × ι) (1,l)))

theorem abelian_shift (k A G ι : Type*) [Field k] [DivisionRing A] [Algebra k A]
    [CommGroup G] [Module.Free ℤ (Additive G)] [MulSemiringAction G A] (h : Fixes k G A) :
    AbelianShift k A G ι h :=
  let _ := h.smulComm
  free_abelian k A G ι

theorem free_shift (k A G ι : Type*) [Field k] [DivisionRing A] [Algebra k A]
    [Group G] [IsFreeGroup G] [MulSemiringAction G A] (h : Fixes k G A) :
    FreeShift k A G ι h :=
  let _ := h.smulComm
  Hughes.free_group k A G ι

attribute [local instance] scalarAlgebra

/-- Any free abelian action, in the common central base supplied by
the action itself. -/
theorem arbitrary_abelian_action (A G ι : Type*) [DivisionRing A] [CommGroup G]
    [Module.Free ℤ (Additive G)] [MulSemiringAction G A] :
    AbelianShift (scalarField A G) A G ι (scalar_fixed A G) :=
  abelian_shift _ _ _ _ _

/-- Any free group action, including the free nonabelian case. -/
theorem arbitrary_free_action (A G ι : Type*) [DivisionRing A] [Group G]
    [IsFreeGroup G] [MulSemiringAction G A] :
    FreeShift (scalarField A G) A G ι (scalar_fixed A G) :=
  free_shift _ _ _ _ _


/-- For a previously fixed k, centrality in the coefficient fractions
alone suffices. The compatibility proof for the action is inferred. -/
theorem abelian_of_central (k A G ι : Type*) [Field k] [DivisionRing A] [Algebra k A]
    [CommGroup G] [Module.Free ℤ (Additive G)] [MulSemiringAction G A] :
    let _ := uniqueProds_of_free G
    CentralOver k (constants (inclusion A G)) ↔ ∃ h, AbelianShift k A G ι h := by
  let _ := uniqueProds_of_free G
  have he := fixes_iff (k := k) (inclusion A G) (fractions A G).generate
  exact ⟨fun h => ⟨he.mpr h,abelian_shift _ _ _ _ _⟩,fun ⟨h,_⟩ => he.mp h⟩

theorem free_of_central (k A G ι : Type*) [Field k] [DivisionRing A] [Algebra k A]
    [Group G] [IsFreeGroup G] [MulSemiringAction G A] :
    CentralOver k (constants (Hughes.ofRing A G)) ↔ ∃ h, FreeShift k A G ι h := by
  have he := fixes_iff (k := k) (Hughes.ofRing A G) (Hughes.full A G).generates
  exact ⟨fun h => ⟨he.mpr h,free_shift _ _ _ _ _⟩,fun ⟨h,_⟩ => he.mp h⟩

end SkewGroup
end
end FreeCenter
