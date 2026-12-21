module

public import FreeCenter.Stable.Unique

/-! The torsion submodule of the cokernel in `thm:ring`(c),
line 1444. A matrix acts on columns on the left. Its cokernel is
a right module, so its scalars use the opposite ring. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

namespace Reduction

open Matrix MulOpposite

variable {E R : Type*} [DivisionRing E] [Ring R]
  {m n r : ℕ}

def columns (A : Mat R m n) : (Fin n → R) →ₗ[Rᵐᵒᵖ] (Fin m → R) where
  toFun := A.mulVec
  map_add' := A.mulVec_add
  map_smul' a v := Matrix.mulVec_smul A a v

abbrev Coker (A : Mat R m n) := (Fin m → R) ⧸ (columns A).range

def cls (A : Mat R m n) := (columns A).range.mkQ

theorem cls_zero (A : Mat R m n) (x : Fin m → R) :
    cls A x = 0 ↔ ∃ y, A.mulVec y = x := Submodule.Quotient.mk_eq_zero _

theorem cls_onto (A : Mat R m n) : Function.Surjective (cls A) :=
  Submodule.Quotient.mk_surjective _

variable [Nontrivial R] (T : Alternating E R)

/-- An element is torsion if some nonzero scalar on the right kills it.
The two closure properties follow from the common multiple theorem. -/
def torsion (A : Mat R m n) : Submodule Rᵐᵒᵖ (Coker A) where
  carrier := {x | ∃ a : R, a ≠ 0 ∧ op a • x = 0}
  zero_mem' := ⟨1,one_ne_zero,smul_zero _⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    obtain ⟨u,v,hu,he⟩ := T.common_right a b hb
    refine ⟨a*u,T.mul_ne ha hu,?_⟩
    rw [smul_add,op_mul,mul_smul,hx,smul_zero,zero_add,← op_mul,he,op_mul,mul_smul,hy,smul_zero]
  smul_mem' := by
    rintro a x ⟨b,hb,hx⟩
    obtain ⟨u,v,hu,he⟩ := T.common_right a.unop b hb
    exact ⟨u,hu,by rw [← mul_smul,← op_unop a,← op_mul,he,op_mul,mul_smul,hx,smul_zero]⟩

theorem torsion_iff (A : Mat R m n) (x : Coker A) :
    x ∈ torsion T A ↔ ∃ a : R, a ≠ 0 ∧ op a • x = 0 := Iff.rfl

def TorsionSize (A : Mat R m n) (d : ℕ) :=
  let _ := Module.compHom (torsion T A) T.base.op
  Module.Finite Eᵐᵒᵖ (torsion T A) ∧ Module.finrank Eᵐᵒᵖ (torsion T A) = d

theorem size_of_equiv (A B : Mat R m n) (e : Coker A ≃ₗ[Rᵐᵒᵖ] Coker B)
    {d : ℕ} (h : TorsionSize T A d) : TorsionSize T B d := by
  let _ := Module.compHom (torsion T A) T.base.op
  let _ := Module.compHom (torsion T B) T.base.op
  have he : (torsion T A).map e.toLinearMap = torsion T B := by
    ext x
    constructor
    · rintro ⟨y,⟨a,ha,hz⟩,rfl⟩
      exact ⟨a,ha,by rw [← map_smul,hz,map_zero]⟩
    rintro ⟨a,ha,hz⟩
    refine ⟨e.symm x,⟨a,ha,?_⟩,e.apply_symm_apply x⟩
    rw [← map_smul,hz,map_zero]
  let f := e.ofSubmodules _ _ he
  let g : torsion T A ≃ₗ[Eᵐᵒᵖ] torsion T B :=
    { f.toAddEquiv with map_smul' := fun a x => map_smul f (T.base.op a) x }
  have : Module.Finite Eᵐᵒᵖ (torsion T A) := h.1
  exact ⟨Module.Finite.equiv g,g.finrank_eq.symm.trans h.2⟩


section Change

variable {A B : Mat R m n} (P : (Mat R m m)ˣ) (Q : (Mat R n n)ˣ)
    (h : P.val * A * Q.val = B)

def onCoker (h : P.val * A * Q.val = B) : Coker A →ₗ[Rᵐᵒᵖ] Coker B :=
  (columns A).range.mapQ (columns B).range (columns P.val) (by
    rintro _ ⟨x,rfl⟩
    refine ⟨Q.inv.mulVec x,?_⟩
    change B.mulVec (Q.inv.mulVec x) = P.val.mulVec (A.mulVec x)
    rw [← h,mulVec_mulVec,Matrix.mul_assoc,Units.val_inv,Matrix.mul_one,mulVec_mulVec])

omit [Nontrivial R] in
theorem onCoker_cls (x : Fin m → R) :
    onCoker P Q h (cls A x) = cls B (P.val.mulVec x) := rfl

omit [Nontrivial R] in
theorem onCoker_inj : Function.Injective (onCoker P Q h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨x,rfl⟩ := cls_onto A y
  rw [onCoker_cls,cls_zero] at hy
  obtain ⟨v,hv⟩ := hy
  apply (cls_zero A _).mpr
  refine ⟨Q.val.mulVec v,?_⟩
  have he := congrArg P.inv.mulVec hv
  rw [← h,mulVec_mulVec,mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_val,
    Matrix.one_mul, Matrix.one_mulVec] at he
  rwa [mulVec_mulVec]

omit [Nontrivial R] in
theorem onCoker_surj : Function.Surjective (onCoker P Q h) := by
  intro y
  obtain ⟨x,rfl⟩ := cls_onto B y
  exact ⟨cls A (P.inv.mulVec x),by rw [onCoker_cls,mulVec_mulVec,Units.val_inv,Matrix.one_mulVec]⟩

/-- Two-sided operations preserve the dimension of cokernel torsion. -/
theorem Equivalent.torsion_iff (he : Equivalent A B) (d : ℕ) :
    TorsionSize T A d ↔ TorsionSize T B d := by
  obtain ⟨p,q,h⟩ := he
  let e := LinearEquiv.ofBijective (onCoker p q h) ⟨onCoker_inj p q h,onCoker_surj p q h⟩
  exact ⟨size_of_equiv T A B e,size_of_equiv T B A e.symm⟩

end Change

end Reduction
end
end FreeCenter
