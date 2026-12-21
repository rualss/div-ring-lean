module

public import FreeCenter.Intermediate.Dihedral

/-! Rotational and reflected extensions in `thm:fields`(a,b).
For p=0 the rotation field is E itself. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)

open Dih


abbrev Esub := T.inE.toRingHom.fieldRange

def rotationField (p : ℕ) := Subfield.closure (insert ((T.tD : T.D)^p) (Set.range T.inE))

theorem rotation_le (p) : T.Esub ≤ T.rotationField p :=
  fun _ hx => Subfield.subset_closure (Or.inr hx)

theorem power_rotation (p : ℕ) {i : ℤ} (hi : i ∈ step p) :
    (↑(T.tD^i) : T.D) ∈ T.rotationField p := by
  obtain ⟨j,rfl⟩ := Int.mem_zmultiples_iff.mp hi
  rw [Units.val_zpow_eq_zpow_val,zpow_mul,zpow_natCast]
  exact zpow_mem (Subfield.subset_closure (Set.mem_insert _ _)) _

theorem rotation_zero : T.rotationField 0 = T.Esub := by
  refine le_antisymm ?_ (T.rotation_le _)
  rw [rotationField,Subfield.closure_le,pow_zero]
  exact Set.insert_subset (one_mem _) (fun _ hx => hx)

theorem rotation_all : T.crossed.field rotations = T.Q := by
  have hs : T.crossed.K ≤ T.Q := by rintro _ ⟨a,rfl⟩; exact T.coeff_mem _
  apply le_antisymm
  · apply T.crossed.field_le (h := hs)
    rintro _ ⟨i,rfl⟩
    change (↑(T.tD^i) : T.D) ∈ T.Q
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem T.t_mem _
  · apply Subfield.closure_le.mpr
    refine Set.insert_subset ?_ (fun _ hx => T.crossed.base_field _ hx)
    have h : (↑(T.tD^(1 : ℤ)) : T.D) ∈ T.crossed.field rotations :=
      T.crossed.group_le_field _ (rot_mem 1)
    rwa [zpow_one] at h

def blade (i : ℤ) := T.tD^i * T.sD

theorem v_blade (i) : T.v (Dih.flip i) = T.blade i := T.v_flip _

theorem blade_square (i) : T.blade i ^ 2 = T.cD := by
  rw [blade,pow_two,mul_assoc,← mul_assoc T.sD,T.s_pow,mul_assoc _ T.sD,
    ← mul_assoc,← zpow_add,add_neg_cancel,zpow_zero,one_mul,← pow_two,T.sD_square]

theorem blade_odd (i) : T.G.Odd (T.blade i) := by
  rw [blade, Units.val_mul,Units.val_zpow_eq_zpow_val]
  exact Grading.Even.mul_odd (T.even_Q (zpow_mem T.t_mem _)) T.odd_s

theorem blade_t (i) : ad (T.blade i) T.tD = (T.tD : T.D)⁻¹ := by
  rw [blade,ad_mul,ad_s_t,ad_eq_iff,Units.val_zpow_eq_zpow_val]
  exact ((Commute.refl (T.tD : T.D)).inv_right₀.zpow_left₀ i).eq

theorem rotation_reflected (p i) : StableEven T.G (T.blade i) (T.rotationField p) := by
  have he : T.rotationField p ≤ T.G.even := by
    apply Subfield.closure_le.mpr
    refine Set.insert_subset (T.even_Q (pow_mem T.t_mem _)) ?_
    rintro _ ⟨a,rfl⟩
    exact T.even_E a
  refine ⟨T.blade_odd _,he,?_,?_⟩
  · rw [← Units.val_mul,← pow_two,T.blade_square]
    exact T.rotation_le p (range_self T.inE _)
  · suffices hh : T.rotationField p ≤ (T.rotationField p).comap (ad (T.blade i)).toRingHom from
      fun _ hx => hh hx
    apply Subfield.closure_le.mpr
    rintro _ (rfl | ⟨a,rfl⟩)
    · change ad _ ((T.tD : T.D)^p) ∈ T.rotationField p
      rw [map_pow,blade_t,inv_pow]
      exact inv_mem (Subfield.subset_closure (Set.mem_insert _ _))
    · change ad (T.blade i) (T.inE a) ∈ T.rotationField p
      rw [blade,ad_mul,T.ad_s,T.ad_pow]
      exact T.rotation_le p (range_self T.inE _)

theorem reflected_field (p i) :
    T.crossed.field (reflected (step p) i) =
      Subfield.closure (insert (T.blade i : T.D) (T.rotationField p : Set T.D)) := by
  let H := reflected (step p) i
  let P := Subfield.closure (insert (T.blade i : T.D) (T.rotationField p : Set T.D))
  have hk : T.crossed.K ≤ P := fun _ hx =>
    Subfield.subset_closure (Or.inr (T.rotation_le _ hx))
  apply le_antisymm
  · apply T.crossed.field_le (h := hk)
    rw [reflected_le]
    constructor
    · exact fun a ha => (show (↑(T.tD^a) : T.D) ∈ P from
        Subfield.subset_closure (Or.inr (T.power_rotation _ ha)))
    · change (T.v (Dih.flip i) : T.D) ∈ P
      rw [T.v_blade]
      exact Subfield.subset_closure (Set.mem_insert _ _)
  · apply Subfield.closure_le.mpr
    apply Set.insert_subset
    · rw [← T.v_blade]
      exact T.crossed.group_le_field _ (flip_self ..)
    · apply (show T.rotationField p ≤ T.crossed.field H from ?_)
      apply Subfield.closure_le.mpr
      refine Set.insert_subset ?_ (fun _ hx => T.crossed.base_field H hx)
      have ht : (↑(T.tD^(p : ℤ)) : T.D) ∈ T.crossed.field H :=
        T.crossed.group_le_field H (rot_reflected.mpr (AddSubgroup.mem_zmultiples _))
      rwa [Units.val_zpow_eq_zpow_val,zpow_natCast] at ht

theorem reflected_coordinates (p i) (x : T.D) :
    x ∈ T.crossed.field (reflected (step p) i) ↔
      ∃! q : T.rotationField p × T.rotationField p, q.1.val + q.2.val*T.blade i = x := by
  rw [reflected_field,(T.rotation_reflected p i).closure_iff]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    refine ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl,?_⟩
    rintro ⟨⟨d,hd⟩,⟨e,he⟩⟩ hh
    change d+e*T.blade i = a+b*T.blade i at hh
    let h := T.rotation_reflected p i
    have hu := T.G.parts_unique (h.even hd) ((show T.G.Even e from h.even he).mul_odd h.odd)
    rw [hh] at hu
    have hv := T.G.parts_unique (h.even ha) ((show T.G.Even b from h.even hb).mul_odd h.odd)
    exact Prod.ext (Subtype.ext (hu.1.symm.trans hv.1))
      (Subtype.ext ((Units.mul_left_inj _).mp (hu.2.symm.trans hv.2)))
  · rintro ⟨q,hq,_⟩
    exact ⟨_,q.1.prop,_,q.2.prop,hq⟩

end Twins
end
end FreeCenter
