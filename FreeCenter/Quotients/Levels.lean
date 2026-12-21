module

public import FreeCenter.Recovery.A
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The subgroups H_m of `aux:Hm` and their exact indices,
including m = 0. See `thm:B` and `cor:B1`(a). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open Multiplicative

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C]


abbrev line (m : ℕ) := Subgroup.zpowers (ofAdd (m : ℤ))

theorem mem_line (m : ℕ) (x : Multiplicative ℤ) :
    x ∈ line m ↔ (m : ℤ) ∣ x.toAdd := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨i,rfl⟩
    rw [toAdd_zpow,smul_eq_mul,toAdd_ofAdd]
    exact dvd_mul_left _ _
  rintro ⟨i,hi⟩
  exact ⟨i,toAdd.injective (by rw [toAdd_zpow,smul_eq_mul,toAdd_ofAdd,hi,mul_comm])⟩

theorem line_one : line 1 = ⊤ := top_unique fun _ _ => (mem_line _ _).mpr (by simp)

theorem index_line (m : ℕ) : (line m).index = m := by
  let e := ofAdd (1:ℤ)
  have he : Subgroup.zpowers e = ⊤ := line_one
  have hh : ofAdd (m:ℤ) = e^(m:ℤ) := toAdd.injective (by
    rw [toAdd_zpow,smul_eq_mul]; exact (mul_one _).symm)
  rw [line,hh,Subgroup.index_zpowers_zpow he,orderOf_eq_card_of_zpowers_eq_top he,
    Nat.card_eq_zero_of_infinite]
  simp

theorem all_lines (H : Subgroup (Multiplicative ℤ)) : ∃ m, H = line m := by
  obtain ⟨g,rfl⟩ := H.isCyclic_iff_exists_zpowers_eq.mp inferInstance
  refine ⟨g.toAdd.natAbs,?_⟩
  by_cases h : 0 ≤ g.toAdd
  · rw [line,Int.natCast_natAbs,abs_of_nonneg h,ofAdd_toAdd]
  rw [line,Int.natCast_natAbs,abs_of_neg (not_le.mp h),ofAdd_neg,ofAdd_toAdd,Subgroup.zpowers_inv]

namespace Model

variable (M : Model.{u} k C) (m : ℕ)

def Hm : Subgroup M.Dˣ := (line m).comap M.fields.χ
instance Hm_normal : (M.Hm m).Normal := Subgroup.Normal.comap inferInstance _

theorem mem_Hm (x : M.Dˣ) : x ∈ M.Hm m ↔ (m : ℤ) ∣ degree M.fields.χ x :=
  mem_line ..

theorem N_le : M.N ≤ M.Hm m := M.main.kernel.ge.trans (Subgroup.ker_le_comap ..)
theorem scalars_le : Scalars k M.D ≤ M.Hm m := M.main.scalars.trans (M.N_le m)
theorem center_le : Subgroup.center M.Dˣ ≤ M.Hm m := M.unit_center.le.trans (M.scalars_le m)

theorem Hm_zero : M.Hm 0 = M.N := by
  apply SetLike.ext
  intro x
  rw [mem_Hm,Nat.cast_zero,zero_dvd_iff,degree_eq_zero,M.main.kernel]

theorem Hm_one : M.Hm 1 = ⊤ := by rw [Hm,line_one,Subgroup.comap_top]

theorem Hm_index : (M.Hm m).index = m :=
  ((line m).index_comap_of_surjective M.main.surjective).trans (index_line m)

theorem Hm_finite : (M.Hm m).FiniteIndex ↔ 0 < m := by
  rw [Subgroup.finiteIndex_iff,Hm_index,Nat.pos_iff_ne_zero]

theorem intermediate {H : Subgroup M.Dˣ} (hh : M.N ≤ H) : ∃ m, H = M.Hm m := by
  obtain ⟨m,hm⟩ := all_lines (H.map M.fields.χ)
  exact ⟨m,by rw [Hm,← hm,Subgroup.comap_map_eq_self (M.main.kernel.le.trans hh)]⟩

theorem contains_N {H : Subgroup M.Dˣ} [H.FiniteIndex] : M.N ≤ H := by
  intro x hx
  let f := (QuotientGroup.mk' H.normalCore).comp M.N.subtype
  have he := M.divisible.map_eq_one f ⟨x,hx⟩
  exact H.normalCore_le ((QuotientGroup.eq_one_iff x).mp he)

theorem finite_index (H : Subgroup M.Dˣ) : H.FiniteIndex ↔ ∃ m : ℕ, 0 < m ∧ H = M.Hm m := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := M.intermediate (M.contains_N (H := H))
    subst H
    exact ⟨m,(M.Hm_finite m).mp h,rfl⟩
  rintro ⟨m,hm,rfl⟩
  exact (M.Hm_finite m).mpr hm

def degreeMap : M.Hm m →* line m :=
  (M.fields.χ.comp (M.Hm m).subtype).codRestrict _ (fun x => x.prop)

theorem degreeMap_val (x : M.Hm m) : (M.degreeMap m x).val = M.fields.χ x.val := rfl

theorem degreeMap_surj : Function.Surjective (M.degreeMap m) := by
  rintro ⟨a,ha⟩
  obtain ⟨x,rfl⟩ := M.main.surjective a
  exact ⟨⟨x,ha⟩,rfl⟩

def includeN : M.N →* M.Hm m := Subgroup.inclusion (M.N_le m)

theorem degreeMap_ker : (M.degreeMap m).ker = (M.includeN m).range := by
  ext1 x
  rw [MonoidHom.mem_ker,← Subtype.val_inj,degreeMap_val,Subgroup.coe_one,← MonoidHom.mem_ker,
    M.main.kernel]
  constructor
  · exact fun h => ⟨⟨x,h⟩,rfl⟩
  rintro ⟨a,rfl⟩
  exact a.prop

theorem degreeMap_N (x : M.N) : M.degreeMap m (M.includeN m x) = 1 :=
  MonoidHom.mem_ker.mp (by rw [M.degreeMap_ker]; exact ⟨_,rfl⟩)


theorem includeN_val (x : M.N) : (M.includeN m x).val = x.val := rfl

theorem derived_Hm : ⁅M.Hm m,M.Hm m⁆ = M.N := by
  refine le_antisymm (Subgroup.commutator_mono le_top le_top) ?_
  exact M.main.perfect.ge.trans (Subgroup.commutator_mono (M.N_le _) (M.N_le _))

theorem comm_Hm : commutator (M.Hm m) = (M.includeN m).range := by
  apply Subgroup.map_injective (M.Hm m).subtype_injective
  rw [map_commutator_eq,Subgroup.range_subtype,M.derived_Hm,← MonoidHom.range_comp]
  exact (Subgroup.range_subtype M.N).symm

theorem centralizer_N : Subgroup.centralizer (M.N : Set M.Dˣ) = Subgroup.center M.Dˣ := by
  have := M.nontrivial_N
  have := M.perfect
  apply centralizer_subnormal (Subgroup.Normal.isSubnormal inferInstance)
  intro h
  apply M.normally_Y.noncentral (MonoidHom.id _) Function.surjective_id
  exact Subgroup.mem_center_iff.mpr (fun x => Subtype.ext (Subgroup.mem_center_iff.mp
    (h M.Y.prop) x.val))

end Model
end
end FreeCenter
