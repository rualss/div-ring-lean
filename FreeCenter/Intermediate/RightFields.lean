module

public import FreeCenter.Intermediate.Result

/-! Side independence in `thm:fields`(a). A nontrivial intermediate
division ring is finite over E on the right exactly when it is finite
on the left. Both dimensions are then two. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w}

open Amalgam MulOpposite

namespace Twins

variable (T : Twins.{u} k)

open Dih

/-- Right dimension is calculated over the opposite division rings. -/
def rightFinite (P : T.Intermediate) : Prop :=
  let _ := Module.compHom P.valᵐᵒᵖ (T.includeE P).op
  Module.Finite T.Eᵐᵒᵖ P.valᵐᵒᵖ

theorem finite_right_no_step (P : T.Intermediate) (hf : T.rightFinite P) :
    steps (T.crossed.groupOf P P.prop) = ⊥ := by
  let _ := Module.compHom P.valᵐᵒᵖ (T.includeE P).op
  have : Module.Finite T.Eᵐᵒᵖ P.valᵐᵒᵖ := hf
  let H := T.crossed.groupOf P P.prop
  obtain ⟨n,hn⟩ := steps_cyclic (steps H)
  by_cases hz : n = 0
  · rw [hn,hz,Nat.cast_zero,AddSubgroup.zmultiples_zero_eq_bot]
  have hp : (T.tD : T.D)^n ∈ P.val := by
    have hh : (n : ℤ) ∈ steps H := hn.symm ▸ AddSubgroup.mem_zmultiples _
    change (↑(T.tD ^ (n : ℤ)) : T.D) ∈ P.val at hh
    rwa [zpow_natCast, Units.val_pow_eq_pow_val] at hh
  let x : P.val := ⟨_,hp⟩
  apply False.elim
  apply Module.Finite.not_linearIndependent_of_infinite (R := T.Eᵐᵒᵖ) (fun j : ℕ => op (x^j))
  apply linearIndependent_iff'.mpr
  intro s a he
  let c (j : ℕ) := (T.σ ^ (n*j)) (unop (a j))
  have h := congrArg P.val.subtype (congrArg (opAddEquiv.symm) he)
  rw [map_sum,map_zero,map_sum,map_zero] at h
  have ht : ∀ j ∈ s, c j = 0 := by
    apply (T.independent_t.pow hz).nat s c
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    change T.inE (c j) * ((T.tD : T.D)^n)^j = P.val.subtype (x^j * T.includeE P (unop (a j)))
    rw [map_mul,map_pow]
    have he := (ad_eq_iff ..).mp (T.ad_pow (n*j : ℕ) (unop (a j)))
    rw [zpow_natCast,zpow_natCast,Units.val_pow_eq_pow_val,pow_mul] at he
    exact he.symm
  intro j hj
  apply unop_injective
  exact (map_eq_zero_iff _ (T.σ ^ (n*j)).injective).mp (ht j hj)

theorem blade_action (j : ℤ) (x : T.E) :
    (T.blade j : T.D) * T.inE x = T.inE ((T.σ ^ j) (T.τ x)) * ↑(T.blade j) := by
  apply (ad_eq_iff ..).mp
  rw [blade,ad_mul,ad_s,ad_pow]

theorem small_right_degree (P : T.Intermediate) (j : ℤ) (h : P.val = T.extension 0 j) :
    DegreeTwo (T.includeE P).op := by
  have hm : (T.blade j : T.D) ∈ P.val := by
    rw [h,small_extension]
    exact ⟨0,1,by simp⟩
  let s : P.val := ⟨_,hm⟩
  apply degree_two _ (op s)
  intro x
  let e := T.τ.trans (T.σ ^ j)
  obtain ⟨a,b,he⟩ := (T.small_extension j x.unop.val).mp (h ▸ x.unop.prop)
  refine ⟨(op a,op (e.symm b)),?_,?_⟩
  · apply unop_injective
    apply Subtype.ext
    change T.inE a + T.blade j * T.inE (e.symm b) = x.unop.val
    rw [T.blade_action,show (T.σ^j) (T.τ _) = _ from e.apply_symm_apply b,he]
  · rintro ⟨d,f⟩ hh
    have hh' : T.inE d.unop + T.blade j * T.inE f.unop = x.unop.val :=
      congrArg (fun y : P.valᵐᵒᵖ => y.unop.val) hh
    rw [T.blade_action,he] at hh'
    have h₁ := T.G.parts_unique (T.even_E d.unop)
      ((T.even_E (e f.unop)).mul_odd (T.blade_odd j))
    change T.inE d.unop + T.inE (e f.unop) * T.blade j = _ at hh'
    rw [hh'] at h₁
    have h₂ := T.G.parts_unique (T.even_E a) ((T.even_E b).mul_odd (T.blade_odd j))
    have ha := T.inE.toRingHom.injective (h₁.1.symm.trans h₂.1)
    have hb := T.inE.toRingHom.injective ((Units.mul_left_inj _).mp (h₁.2.symm.trans h₂.2))
    exact Prod.ext (unop_injective ha) (unop_injective (e.eq_symm_apply.mpr hb))

end Twins

namespace Limits

variable {S : Start.{u,v,w} k ι} {I : IntervalChain S} (L : Limits I) [Nonempty ι]

theorem right_finite_iff (P : L.twins.Intermediate) :
    (P.val ≠ L.twins.Esub ∧ L.twins.rightFinite P) ↔
      ∃ j, P.val = L.twins.extension 0 j := by
  constructor
  · rintro ⟨hn,hf⟩
    let H := L.correspondence.symm P
    have he : H ≠ ⊥ := by
      intro h
      apply hn
      have hh := congrArg L.correspondence h
      change L.correspondence (L.correspondence.symm P) = L.correspondence ⊥ at hh
      rw [OrderIso.apply_symm_apply,OrderIso.map_bot] at hh
      exact congrArg Subtype.val hh
    obtain ⟨j,hj⟩ := Dih.no_steps (L.twins.finite_right_no_step P hf) he
    have h : P = L.correspondence (Dih.reflected ⊥ j) :=
      (L.correspondence.apply_symm_apply P).symm.trans (congrArg L.correspondence hj)
    refine ⟨j,?_⟩
    rw [Twins.extension,Dih.step,Nat.cast_zero,AddSubgroup.zmultiples_zero_eq_bot]
    exact congrArg Subtype.val h
  · rintro ⟨j,hj⟩
    exact ⟨(L.twins.small_degree P j hj).1,(L.twins.small_right_degree P j hj).1⟩

theorem finite_both (P : L.twins.Intermediate) (hn : P.val ≠ L.twins.Esub)
    (hf : L.twins.finiteOver P ∨ L.twins.rightFinite P) :
    DegreeTwo (L.twins.includeE P) ∧ DegreeTwo (L.twins.includeE P).op := by
  obtain ⟨j,hj⟩ := hf.elim (fun h => (L.finite_iff P).mp ⟨hn,h⟩)
    (fun h => (L.right_finite_iff P).mp ⟨hn,h⟩)
  exact ⟨(L.twins.small_degree P j hj).2,L.twins.small_right_degree P j hj⟩

end Limits
end
end FreeCenter
