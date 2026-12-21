module

public import FreeCenter.Stable.DiagonalCoker

/-! The torsion in the normal cokernel is exactly R/aR. Its
dimension over the coefficient division ring is twice the degree
of a, as asserted in `thm:ring` at lines 1443–1444. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

namespace Reduction

open Matrix MulOpposite

variable {E R : Type*} [DivisionRing E] [Ring R]
  {m n r : ℕ}

variable [Nontrivial R] (T : Alternating E R) (a : R) (ha : a ≠ 0) (hm : r < m) (hn : r < n)
local notation "B" => normal a (r+1) m n

include ha hm hn in
theorem normal_size : TorsionSize T B (2*T.degree a) := by
  let _ := T.scalar
  let _ := Module.compHom (torsion T B) T.base.op
  let j : Fin m := ⟨r,hm⟩
  let v (x : R) := (Pi.single j x : Fin m → R)
  have he (x : R) (i : Fin m) (hi : r < i.val) : v x i = 0 :=
    Pi.single_eq_of_ne (show i ≠ j from fun hh => hi.ne (congrArg Fin.val hh.symm)) _
  have hx (x : R) : cls B (v x) ∈ torsion T B :=
    (normal_torsion hm hn T ha _).mpr (he x)
  let f : R →ₗ[Eᵐᵒᵖ] torsion T B :=
    { toFun := fun x => ⟨_,hx x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change cls B (v (x+y)) = cls B (v x) + cls B (v y)
        rw [← map_add]
        exact congrArg (cls B) (Pi.single_add _ _ _)
      map_smul' := by
        intro e x
        apply Subtype.ext
        change cls B (v (T.base.op e • x)) = T.base.op e • cls B (v x)
        rw [← map_smul,show v (T.base.op e • x) = T.base.op e • v x from Pi.single_smul' ..] }
  have hf : Function.Surjective f := by
    rintro ⟨w,hw⟩
    obtain ⟨x,rfl⟩ := cls_onto _ w
    have hh := (normal_torsion hm hn T ha x).mp hw
    refine ⟨x j,Subtype.ext ?_⟩
    change cls B (v (x j)) = cls B x
    rw [← sub_eq_zero,← map_sub,normal_zero_iff a hm hn]
    refine ⟨fun i hi => by rw [Pi.sub_apply,he _ _ hi,hh _ hi,sub_self],0,?_⟩
    rw [mul_zero,Pi.sub_apply,show v (x j) ⟨r,hm⟩ = x j from Pi.single_eq_same ..,sub_self]
  have hk : f.ker = (T.times a).range := by
    ext x
    constructor
    · intro h
      have hz : cls B (v x) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp h)
      obtain ⟨y,hy⟩ := ((normal_zero_iff a hm hn _).mp hz).2
      exact ⟨y,hy.trans (Pi.single_eq_same ..)⟩
    rintro ⟨y,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    apply (normal_zero_iff a hm hn _).mpr
    exact ⟨he _,y,(show v (a*y) j = a*y from Pi.single_eq_same ..).symm⟩
  let e := (Submodule.quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hf)
  have : Module.Finite Eᵐᵒᵖ (R ⧸ (T.times a).range) := T.finite_codim ha
  exact ⟨Module.Finite.equiv e,e.finrank_eq.symm.trans (T.even_codim ha)⟩

/-- Matrix operations preserve this number, including in the rectangular case. -/
theorem torsion_size {A : Mat R m n} (hm : r < m) (hn : r < n)
    (h : Equivalent A (normal a (r+1) m n)) (ha : a ≠ 0) :
    TorsionSize T A (2*T.degree a) :=
  (h.torsion_iff T _).mpr (normal_size T a ha hm hn)

end Reduction
end
end FreeCenter
