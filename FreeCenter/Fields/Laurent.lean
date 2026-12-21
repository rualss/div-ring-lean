module

public import FreeCenter.Fields.Powers

/-! The skew Laurent ring and the coefficient division ring Q of
`aux:ring`, inside the full division ring of fractions. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open SkewMonoidAlgebra Multiplicative

@[instance_reducible] def shiftAction : MulSemiringAction (Multiplicative ℤ) T.E where
  smul m a := (T.σ ^ m.toAdd) a
  one_smul a := by
    change (T.σ ^ (0 : ℤ)) a = a
    rw [zpow_zero,AlgEquiv.one_apply]
  mul_smul a b x := by
    change (T.σ ^ (a*b).toAdd) x = _
    rw [toAdd_mul,zpow_add]
    rfl
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  smul_one _ := map_one _
  smul_mul _ _ _ := map_mul _ _ _

attribute [local instance] shiftAction

def shifts : Multiplicative ℤ →* T.Dˣ where
  toFun g := T.tD ^ g.toAdd
  map_one' := by simp
  map_mul' g h := by rw [toAdd_mul,zpow_add]

theorem ad_pow (n : ℤ) (x : T.E) :
    ad (T.tD ^ n) (T.inE x) = T.inE ((T.σ ^ n) x) := by
  induction n using Int.induction_on generalizing x with
  | zero => rw [zpow_zero,zpow_zero,ad_one,AlgEquiv.one_apply]
  | succ n ih =>
    rw [zpow_add_one,zpow_add_one,ad_mul,ad_t,ih,AlgEquiv.mul_apply]
  | pred n ih =>
    have he : ad T.tD⁻¹ (T.inE x) = T.inE (T.σ.symm x) := by
      apply (ad T.tD).injective
      rw [← ad_mul,mul_inv_cancel,ad_one,ad_t,AlgEquiv.apply_symm_apply]
    rw [zpow_sub_one,zpow_sub_one,ad_mul,he,ih,AlgEquiv.mul_apply]
    rfl

theorem shift_action (g : Multiplicative ℤ) (x : T.E) :
    T.inE.toRingHom (g • x) = ad (T.shifts g) (T.inE x) := (T.ad_pow _ _).symm

abbrev Laurent := SkewMonoidAlgebra T.E (Multiplicative ℤ)

def poly : T.Laurent →+* T.D := SkewGroup.substitute T.inE.toRingHom T.shifts T.shift_action

theorem poly_single (n : ℤ) (x : T.E) :
    T.poly (single (ofAdd n) x) = T.inE x * (T.tD : T.D)^n := by
  rw [poly,SkewGroup.substitute_single]
  exact congrArg (T.inE x * ·) (Units.val_zpow_eq_zpow_val ..)

theorem poly_injective : Function.Injective T.poly := by
  apply SkewGroup.substitute_injective
  intro s a he
  apply T.independent_t.reindex Multiplicative.toAdd Multiplicative.toAdd.injective s a
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) he
  exact congrArg (_ * ·) (Units.val_zpow_eq_zpow_val T.tD j.toAdd).symm

theorem poly_coeff (x : T.E) : T.inE x ∈ T.poly.range :=
  RingHom.mem_range.mpr ⟨single (ofAdd 0) x,(T.poly_single _ _).trans (by rw [zpow_zero,mul_one])⟩

theorem poly_pow (m : ℤ) : (T.tD : T.D)^m ∈ T.poly.range :=
  RingHom.mem_range.mpr ⟨single (ofAdd m) 1,(T.poly_single _ _).trans (by rw [map_one,one_mul])⟩

theorem poly_t : (T.tD : T.D) ∈ T.poly.range := by simpa using T.poly_pow 1

theorem poly_le : T.poly.range ≤ T.ofR.range := by
  rintro _ ⟨p,rfl⟩
  induction p using SkewMonoidAlgebra.induction_on' with
  | single n x =>
    change T.poly (single (ofAdd n.toAdd) x) ∈ _
    rw [poly_single]
    exact mul_mem (T.ofR.mem_range_self (T.i x))
      (RingHom.mem_range.mpr ⟨↑(T.t ^ n.toAdd),
        (congrArg Units.val (map_zpow T.inR T.t n.toAdd)).trans (Units.val_zpow_eq_zpow_val ..)⟩)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq

theorem ad_s_t : ad T.sD (T.tD : T.D) = (T.tD : T.D)⁻¹ := by
  rw [ad_unit,T.sD_reflect,Units.val_inv_eq_inv_val]

theorem poly_ad {x : T.D} (hx : x ∈ T.poly.range) : ad T.sD x ∈ T.poly.range := by
  obtain ⟨p,rfl⟩ := hx
  induction p using SkewMonoidAlgebra.induction_on' with
  | single n x =>
    change ad T.sD (T.poly (single (ofAdd n.toAdd) x)) ∈ _
    rw [poly_single,map_mul,ad_s,map_zpow₀,ad_s_t,inv_zpow,← zpow_neg]
    exact mul_mem (T.poly_coeff _) (T.poly_pow _)
  | add p q hp hq => rw [map_add,map_add]; exact add_mem hp hq

def Q := Subfield.closure (insert (T.tD : T.D) (Set.range T.inE))

theorem coeff_mem (x) : T.inE x ∈ T.Q := Subfield.subset_closure (Or.inr ⟨x,rfl⟩)
theorem t_mem : (T.tD : T.D) ∈ T.Q := Subfield.subset_closure (Set.mem_insert _ _)

theorem Q_eq : T.Q = Subfield.closure (Set.range T.poly) := by
  apply le_antisymm
  · apply Subfield.closure_mono
    exact Set.insert_subset T.poly_t (by rintro _ ⟨x,rfl⟩; exact T.poly_coeff _)
  · apply Subfield.closure_le.mpr
    rintro _ ⟨p,rfl⟩
    induction p using SkewMonoidAlgebra.induction_on' with
    | single n x =>
      change T.poly (single (ofAdd n.toAdd) x) ∈ _
      rw [poly_single]
      exact mul_mem (T.coeff_mem _) (zpow_mem T.t_mem _)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq

theorem Q_ad {x : T.D} (hx : x ∈ T.Q) : ad T.sD x ∈ T.Q := by
  suffices hh : T.Q ≤ T.Q.comap (ad T.sD).toRingHom from hh hx
  apply Subfield.closure_le.mpr
  rintro _ (rfl | ⟨a,rfl⟩)
  · exact Subfield.mem_comap.mpr (T.ad_s_t.symm ▸ inv_mem T.t_mem)
  · exact Subfield.mem_comap.mpr ((T.ad_s a).symm ▸ T.coeff_mem _)

end Twins
end
end FreeCenter
