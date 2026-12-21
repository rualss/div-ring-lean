module

public import FreeCenter.Stable.Sum
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! The left quotient R/Rf of `prop:division`, with scalars
transported back from the double opposite. Used in the basis
calculation at lines 1434–1435 of `thm:ring`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open MulOpposite

/-- Scalar structure obtained from the given inclusion of E in R. -/
@[instance_reducible] def quotientScalars (a : T.R) : Module T.E (T.R ⧸ Ideal.span {a}) :=
  Module.compHom _ T.i

theorem left_codimension {a : T.R} (ha : a ≠ 0) :
    let _ := T.quotientScalars a
    Module.Finite T.E (T.R ⧸ Ideal.span {a}) ∧
    Module.finrank T.E (T.R ⧸ Ideal.span {a}) = 2*T.alt.degree a := by
  let _ := T.quotientScalars a
  let _ := T.alt.dual.scalar
  let U := Ideal.span {a}
  let V := (T.alt.dual.times (op a)).range
  have he (x : T.R) : x ∈ U ↔ op x ∈ V := by
    rw [show U = Ideal.span _ from rfl,Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨op y,rfl⟩
    rintro ⟨y,hy⟩
    exact ⟨y.unop,congrArg unop hy⟩
  let f : (T.R ⧸ U) →+ (T.Rᵐᵒᵖ ⧸ V) :=
    QuotientAddGroup.map U.toAddSubgroup V.toAddSubgroup (opAddEquiv (α := T.R)).toAddMonoidHom
      (fun x hx => (he x).mp hx)
  have hf : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero U).mpr ((he x).mpr
        ((Submodule.Quotient.mk_eq_zero V).mp hx))
    intro y
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨U.mkQ y.unop,rfl⟩
  let e := AddEquiv.ofBijective f hf
  let s := RingEquiv.opOp T.E
  have hs (r : T.E) (m : T.R ⧸ U) : e (r • m) = s r • e m := by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rfl
  have hr := rank_eq_of_equiv_equiv s e s.bijective hs
  obtain ⟨_,hV,_,hd⟩ := T.codims ha
  have : Module.Finite T.Eᵐᵒᵖᵐᵒᵖ (T.Rᵐᵒᵖ ⧸ V) := hV
  let g : (T.Rᵐᵒᵖ ⧸ V) →ₛₗ[s.symm.toRingHom] (T.R ⧸ U) :=
    { e.symm.toAddMonoidHom with
      map_smul' := by
        intro r x
        obtain ⟨t,rfl⟩ := s.surjective r
        obtain ⟨y,rfl⟩ := e.surjective x
        change e.symm _ = s.symm (s t) • e.symm (e y)
        rw [← hs,s.symm_apply_apply,e.symm_apply_apply,e.symm_apply_apply] }
  exact ⟨Module.Finite.of_surjective g e.symm.surjective,(congrArg Cardinal.toNat hr).trans hd⟩

end Twins
end
end FreeCenter
