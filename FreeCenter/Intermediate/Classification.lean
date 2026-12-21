module

public import FreeCenter.Intermediate.Extensions
public import FreeCenter.Central.Main

/-! The intermediate fields of finite degree, and the maximal proper
intermediate fields in `thm:fields`(a,b). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)

open Dih


abbrev Intermediate := Set.Ici T.Esub

def includeE (P : T.Intermediate) : T.E →+* P.val :=
  T.inE.toRingHom.codRestrict _ (fun x => (show T.Esub ≤ P.val from P.prop) (range_self T.inE x))

def finiteOver (P : T.Intermediate) : Prop :=
  let _ := Module.compHom P.val (T.includeE P)
  Module.Finite T.E P.val

def extension (p : ℕ) (j : ℤ) := T.crossed.field (reflected (step p) j)

theorem rotation_model (p : ℕ) (hp : 0 < p) :
    let _ := Skew.action (T.σ ^ p).toRingEquiv.toRingHom
    ∃ f : (Skew.model T.E).D →+* T.D, (∀ a, f (Skew.embed T.E a) = T.inE a) ∧
      f (Skew.indeterminate T.E) = (T.tD : T.D)^p ∧ f.fieldRange = T.rotationField p := by
  let _ := Skew.action (T.σ ^ p).toRingEquiv.toRingHom
  have he (a : T.E) : (T.tD : T.D)^p * T.inE.toRingHom a =
      T.inE.toRingHom (SkewPolynomial.φ a) * (T.tD : T.D)^p := by
    have hh := (ad_eq_iff ..).mp (T.ad_pow (p : ℤ) a)
    rw [zpow_natCast,zpow_natCast,Units.val_pow_eq_pow_val] at hh
    change _ = T.inE.toRingHom (((T.σ ^ p).toRingEquiv.toRingHom ^ 1) a) * _
    rw [pow_one]
    exact hh
  obtain ⟨f,hf,hx⟩ := Skew.extend_eval T.inE.toRingHom _ he (T.independent_t.pow hp.ne').nat
  refine ⟨f,hf,hx,?_⟩
  have h := congrArg (Subfield.map f) Skew.skew_generates
  rw [Subfield.map_top,RingHom.map_field_closure,Set.image_insert_eq,hx,← Set.range_comp,
    show f ∘ Skew.embed _ = ⇑T.inE from funext hf] at h
  exact h.symm

theorem finite_no_step (P : T.Intermediate) (hf : T.finiteOver P) :
    steps (T.crossed.groupOf P P.prop) = ⊥ := by
  let _ := Module.compHom P.val (T.includeE P)
  have : Module.Finite T.E P.val := hf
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
  apply Module.Finite.not_linearIndependent_of_infinite (R := T.E) (fun j : ℕ => x^j)
  apply linearIndependent_iff'.mpr
  intro s a he
  apply (T.independent_t.pow hz).nat s a
  have h := congrArg P.val.subtype he
  rw [map_sum,map_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  change _ = P.val.subtype (T.includeE P (a j) * x^j)
  rw [map_mul,map_pow]
  rfl

theorem small_extension (j : ℤ) (x : T.D) :
    x ∈ T.extension 0 j ↔ ∃ a b, x = T.inE a + T.inE b * T.blade j := by
  rw [extension,reflected_field, (T.rotation_reflected _ _).closure_iff,T.rotation_zero]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,he⟩
    exact ⟨a,b,he.symm⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨_,range_self T.inE a,_,range_self T.inE b,rfl⟩

theorem small_degree (P : T.Intermediate) (j : ℤ) (h : P.val = T.extension 0 j) :
    P.val ≠ T.Esub ∧ DegreeTwo (T.includeE P) := by
  have hm : (T.blade j : T.D) ∈ P.val := by
    rw [h,small_extension]
    exact ⟨0,1,by simp⟩
  let s : P.val := ⟨_,hm⟩
  constructor
  · intro he
    have ht : T.G.Even (T.blade j) := by
      obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp (he ▸ hm : (T.blade j : T.D) ∈ T.Esub)
      exact (show T.inE a = _ from ha) ▸ T.even_E a
    exact ht.not_odd (T.blade j).ne_zero (T.blade_odd j)
  · apply degree_two _ s
    intro x
    obtain ⟨a,b,he⟩ := (T.small_extension j x).mp (h ▸ x.prop)
    refine ⟨(a,b),Subtype.ext he.symm,?_⟩
    rintro ⟨d,e⟩ hh
    have he' : T.inE d + T.inE e * T.blade j = T.inE a + T.inE b * T.blade j :=
      (congrArg Subtype.val hh).trans he
    have hu := T.G.parts_unique (T.even_E d) ((T.even_E e).mul_odd (T.blade_odd j))
    rw [he'] at hu
    have hv := T.G.parts_unique (T.even_E a) ((T.even_E b).mul_odd (T.blade_odd j))
    exact Prod.ext (T.inE.toRingHom.injective (hu.1.symm.trans hv.1))
      (T.inE.toRingHom.injective ((Units.mul_left_inj _).mp (hu.2.symm.trans hv.2)))

end Twins

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits
open Dih

variable (L : Limits I) [Nonempty ι]

theorem centralizer_le : centralizer (L.twins.Esub : Set L.twins.D) ≤ L.twins.Esub := by
  change centralizer (Set.range L.twins.inE) ≤ _
  rw [L.centralizer_E]
  rintro _ ⟨a,rfl⟩
  exact RingHom.mem_fieldRange.mpr ⟨_,L.twins.inE.commutes a⟩

/-- Order-preserving correspondence in `thm:fields`. -/
def correspondence : Subgroup Dih ≃o L.twins.Intermediate :=
  L.twins.crossed.correspondence L.twins.separated L.twins.fraction_presentation L.centralizer_le

theorem finite_iff (P : L.twins.Intermediate) :
    (P.val ≠ L.twins.Esub ∧ L.twins.finiteOver P) ↔ ∃ j, P.val = L.twins.extension 0 j := by
  constructor
  · rintro ⟨hn,hf⟩
    let H := L.correspondence.symm P
    have hh : H ≠ ⊥ := by
      intro he
      apply hn
      have hh := congrArg L.correspondence he
      change L.correspondence (L.correspondence.symm P) = L.correspondence ⊥ at hh
      rw [OrderIso.apply_symm_apply,OrderIso.map_bot] at hh
      exact congrArg Subtype.val hh
    obtain ⟨j,hj⟩ := Dih.no_steps (L.twins.finite_no_step P hf) hh
    refine ⟨j,?_⟩
    have h : P = L.correspondence (reflected ⊥ j) :=
      (L.correspondence.apply_symm_apply P).symm.trans (congrArg L.correspondence hj)
    rw [Twins.extension,step,Nat.cast_zero,AddSubgroup.zmultiples_zero_eq_bot]
    exact congrArg Subtype.val h
  · rintro ⟨j,hj⟩
    obtain ⟨hn,hd⟩ := L.twins.small_degree P j hj
    exact ⟨hn,hd.1⟩

theorem maximal_iff (P : L.twins.Intermediate) :
    IsCoatom P ↔ P.val = L.twins.Q ∨ ∃ p : ℕ, p.Prime ∧
      ∃ j : ℤ, 0 ≤ j ∧ j < p ∧ P.val = L.twins.extension p j := by
  rw [← L.correspondence.symm.isCoatom_iff,Dih.coatom_iff]
  have he (H) : L.correspondence.symm P = H ↔ P.val = L.twins.crossed.field H := by
    rw [OrderIso.symm_apply_eq]
    exact Subtype.ext_iff
  simp only [he,Twins.rotation_all,Twins.extension]

end Limits
end
end FreeCenter
