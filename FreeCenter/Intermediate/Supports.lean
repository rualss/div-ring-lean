module

public import FreeCenter.Central.Double
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! Additive supports and the coset argument in `thm:fields`,
lines 1126–1141. The proof works also with noncentral coefficients. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section


structure Crossed (G : Type*) (D : Type*) [Group G] [DivisionRing D] where
  K : Subfield D
  v : G → Dˣ
  one : v 1 = 1
  stable : ∀ g, ∀ x ∈ K, ad (v g) x ∈ K
  mul : ∀ g h, ∃ a ∈ K, (v g : D)*v h = a*v (g*h)

namespace Crossed

variable {D : Type*} [DivisionRing D] {G : Type*} [Group G] (C : Crossed G D)
    {P : Subfield D} {X Y Z : Set G} {x y : D}

/-- Finite sums with coefficients in P and indices in X. -/
def part (P : Subfield D) (X : Set G) : AddSubgroup D :=
  AddSubgroup.closure {z | ∃ g ∈ X, ∃ a ∈ P, z = a*C.v g}

theorem mem {g} (hg : g ∈ X) (hx : x ∈ P) : x*C.v g ∈ C.part P X :=
  AddSubgroup.subset_closure ⟨g,hg,x,hx,rfl⟩

theorem mem_v {g} (hg : g ∈ X) : (C.v g : D) ∈ C.part P X := by
  simpa only [one_mul] using C.mem hg (one_mem P)

theorem base_mem (hx : x ∈ P) (h : 1 ∈ X) : x ∈ C.part P X := by
  simpa only [C.one,Units.val_one,mul_one] using C.mem h hx

theorem mono {P Q : Subfield D} (h : P ≤ Q) (h' : X ⊆ Y) :
    C.part P X ≤ C.part Q Y := by
  apply AddSubgroup.closure_mono
  rintro _ ⟨g,hg,a,ha,rfl⟩
  exact ⟨g,h' hg,a,h ha,rfl⟩

theorem action (g : G) {a} (ha : a ∈ C.K) :
    ∃ b ∈ C.K, (C.v g : D)*a = b*C.v g :=
  ⟨_,C.stable _ _ ha,(ad_eq_iff ..).mp rfl⟩

theorem left_mul (hx : x ∈ P) (hy : y ∈ C.part P X) : x*y ∈ C.part P X := by
  induction hy using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨g,hg,a,ha,rfl⟩ := ht
    rw [← mul_assoc]
    exact C.mem hg (mul_mem hx ha)
  | zero => rw [mul_zero]; exact zero_mem _
  | add s t _ _ hs ht => rw [mul_add]; exact add_mem hs ht
  | neg s _ hs => rw [mul_neg]; exact neg_mem hs

theorem right_mul (hp : C.K ≤ P) (hx : x ∈ C.part P X) (hy : y ∈ C.K) :
    x*y ∈ C.part P X := by
  induction hx using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨g,hg,a,ha,rfl⟩ := ht
    obtain ⟨b,hb,he⟩ := C.action g hy
    rw [mul_assoc,he,← mul_assoc]
    exact C.mem hg (mul_mem ha (hp hb))
  | zero => rw [zero_mul]; exact zero_mem _
  | add s t _ _ hs ht => rw [add_mul]; exact add_mem hs ht
  | neg s _ hs => rw [neg_mul]; exact neg_mem hs

theorem right_letter {g : G} (h : ∀ j ∈ X, j*g ∈ Y) (hx : x ∈ C.part C.K X) :
    x*C.v g ∈ C.part C.K Y := by
  induction hx using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨j,hj,a,ha,rfl⟩ := ht
    obtain ⟨b,hb,he⟩ := C.mul j g
    rw [mul_assoc,he,← mul_assoc]
    exact C.mem (h _ hj) (mul_mem ha hb)
  | zero => rw [zero_mul]; exact zero_mem _
  | add s t _ _ hs ht => rw [add_mul]; exact add_mem hs ht
  | neg s _ hs => rw [neg_mul]; exact neg_mem hs

theorem multiply (h : ∀ i ∈ X, ∀ j ∈ Y, i*j ∈ Z) (hx : x ∈ C.part C.K X)
    (hy : y ∈ C.part C.K Y) : x*y ∈ C.part C.K Z := by
  induction hy using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨j,hj,a,ha,rfl⟩ := ht
    rw [← mul_assoc]
    exact C.right_letter (fun i hi => h i hi j hj) (C.right_mul le_rfl hx ha)
  | zero => rw [mul_zero]; exact zero_mem _
  | add s t _ _ hs ht => rw [mul_add]; exact add_mem hs ht
  | neg s _ hs => rw [mul_neg]; exact neg_mem hs

theorem split (Y : Set G) (hx : x ∈ C.part P X) :
    ∃ a ∈ C.part P Y, ∃ b ∈ C.part P Yᶜ, x = a+b := by
  classical
  induction hx using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨i,hi,a,ha,rfl⟩ := ht
    by_cases h : i ∈ Y
    · exact ⟨_,C.mem h ha,0,zero_mem _,(add_zero _).symm⟩
    exact ⟨0,zero_mem _,_,C.mem (Set.mem_compl h) ha,(zero_add _).symm⟩
  | zero => exact ⟨0,zero_mem _,0,zero_mem _,(add_zero _).symm⟩
  | neg t _ ht =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ht
    exact ⟨_,neg_mem ha,_,neg_mem hb,neg_add ..⟩
  | add s t _ _ hs ht =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hs
    obtain ⟨c,hc,d,hd,rfl⟩ := ht
    exact ⟨_,add_mem ha hc,_,add_mem hb hd,add_add_add_comm ..⟩

theorem finite_support (hx : x ∈ C.part P X) :
    ∃ Y : Set G, Y.Finite ∧ Y ⊆ X ∧ x ∈ C.part P Y := by
  induction hx using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨g,hg,a,ha,rfl⟩ := ht
    exact ⟨{g},Set.finite_singleton _,Set.singleton_subset_iff.mpr hg,C.mem rfl ha⟩
  | zero => exact ⟨∅,Set.finite_empty,Set.empty_subset _,zero_mem _⟩
  | neg s _ hs =>
    obtain ⟨Y,hy,hs,h⟩ := hs
    exact ⟨Y,hy,hs,neg_mem h⟩
  | add s t _ _ hs ht =>
    obtain ⟨Y,hy,hs,h⟩ := hs
    obtain ⟨Z,hz,ht,h'⟩ := ht
    exact ⟨Y ∪ Z,hy.union hz,Set.union_subset hs ht,
      add_mem (C.mono le_rfl Set.subset_union_left h) (C.mono le_rfl Set.subset_union_right h')⟩

theorem take_one {g : G} (hx : x ∈ C.part P (insert g X)) :
    ∃ a ∈ P, ∃ b ∈ C.part P X, x = a*C.v g+b := by
  induction hx using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨j,hj,a,ha,rfl⟩ := ht
    rcases hj with rfl | hj
    · exact ⟨_,ha,0,zero_mem _,(add_zero _).symm⟩
    exact ⟨0,zero_mem _,_,C.mem hj ha,by rw [zero_mul,zero_add]⟩
  | zero => exact ⟨0,zero_mem _,0,zero_mem _,by simp⟩
  | neg s _ hs =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hs
    exact ⟨_,neg_mem ha,_,neg_mem hb,by rw [neg_add,neg_mul]⟩
  | add s t _ _ hs ht =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hs
    obtain ⟨c,hc,d,hd,rfl⟩ := ht
    exact ⟨_,add_mem ha hc,_,add_mem hb hd,by rw [add_mul,add_add_add_comm]⟩


theorem empty (hx : x ∈ C.part P ∅) : x = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | mem t ht => obtain ⟨_,h,_⟩ := ht; exact h.elim
  | zero => rfl
  | neg t _ ht => rw [ht,neg_zero]
  | add s t _ _ hs ht => rw [hs,ht,add_zero]

/-- Every nonzero element can be detected by an index. -/
def Separated : Prop := ∀ x : D, x ≠ 0 → ∃ g : G, x ∉ C.part C.K {g}ᶜ

theorem disjoint (h : C.Separated) (hx : x ∈ C.part C.K X) (hy : x ∈ C.part C.K Xᶜ) : x = 0 := by
  by_contra hn
  obtain ⟨g,hg⟩ := h _ hn
  apply hg
  by_cases hm : g ∈ X
  · exact C.mono le_rfl (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hm)) hy
  exact C.mono le_rfl (by rintro i hi rfl; exact hm hi) hx

/-- R_H as a subring of the same ambient division ring. -/
def ring (H : Subgroup G) : Subring D where
  toAddSubgroup := C.part C.K H
  one_mem' := C.base_mem (one_mem _) (one_mem H)
  mul_mem' := fun hx hy => C.multiply (fun _ a _ b => H.mul_mem a b) hx hy

def field (H : Subgroup G) := Subfield.closure (C.ring H : Set D)

theorem base_ring (H : Subgroup G) (hx : x ∈ C.K) : x ∈ C.ring H :=
  C.base_mem hx (one_mem H)

theorem base_field (H : Subgroup G) : C.K ≤ C.field H :=
  fun _ hx => Subfield.subset_closure (C.base_ring H hx)

theorem inv_index (g : G) : ∃ a ∈ C.K, (C.v g : D)*C.v g⁻¹ = a := by
  obtain ⟨a,ha,he⟩ := C.mul g g⁻¹
  exact ⟨_,ha,by simpa only [mul_inv_cancel,C.one,Units.val_one,mul_one] using he⟩

/-- The subgroup of indices whose monomials belong to P. -/
def groupOf (P : Subfield D) (h : C.K ≤ P) : Subgroup G where
  carrier := {g | (C.v g : D) ∈ P}
  one_mem' := by change (C.v 1 : D) ∈ P; rw [C.one,Units.val_one]; exact one_mem _
  mul_mem' := by
    intro g j hg hj
    obtain ⟨a,ha,he⟩ := C.mul g j
    have hn : a ≠ 0 := left_ne_zero_of_mul (he ▸ mul_ne_zero (C.v g).ne_zero (C.v j).ne_zero)
    have hh := mul_mem (inv_mem (h ha)) (mul_mem hg hj)
    rwa [he,inv_mul_cancel_left₀ hn] at hh
  inv_mem' := by
    intro g hg
    obtain ⟨a,ha,he⟩ := C.inv_index g
    have hh := mul_mem (inv_mem hg) (h ha)
    rwa [← he,inv_mul_cancel_left₀ (C.v g).ne_zero] at hh

theorem mem_group {h : C.K ≤ P} {g} : g ∈ C.groupOf P h ↔ (C.v g : D) ∈ P := Iff.rfl

theorem parts_le {h : C.K ≤ P} {H : Subgroup G} (he : H ≤ C.groupOf P h) :
    C.ring H ≤ P.toSubring := by
  intro x hx
  change x ∈ C.part C.K (H : Set G) at hx
  change x ∈ P
  induction hx using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨i,hi,a,ha,rfl⟩ := ht
    exact mul_mem (h ha) (he hi)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | neg a _ ha => exact neg_mem ha

theorem field_le {h : C.K ≤ P} {H : Subgroup G} (he : H ≤ C.groupOf P h) :
    C.field H ≤ P := Subfield.closure_le.mpr (fun _ hx => C.parts_le he hx)

theorem group_le_field (H : Subgroup G) : H ≤ C.groupOf (C.field H) (C.base_field H) :=
  fun _ hx => Subfield.subset_closure (show _ ∈ C.ring H from C.mem_v hx)

theorem left_out (H : Subgroup G) (hx : x ∈ C.ring H)
    (hy : y ∈ C.part C.K (H : Set G)ᶜ) : x*y ∈ C.part C.K (H : Set G)ᶜ :=
  C.multiply (X := H) (Y := (H : Set G)ᶜ)
    (fun _ hi _ hj hh => hj ((H.mul_mem_cancel_left hi).mp hh)) hx hy

theorem right_out (H : Subgroup G) (hx : x ∈ C.part C.K (H : Set G)ᶜ)
    (hy : y ∈ C.ring H) : x*y ∈ C.part C.K (H : Set G)ᶜ :=
  C.multiply (X := (H : Set G)ᶜ) (Y := H)
    (fun _ hi _ hj hh => hi ((H.mul_mem_cancel_right hj).mp hh)) hx hy

end Crossed
end
end FreeCenter
