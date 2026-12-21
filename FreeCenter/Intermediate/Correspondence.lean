module

public import FreeCenter.Intermediate.Supports

/-! The two inverse maps of `thm:fields`, lines 1110–1116.
Ordinary denominators suffice for all subgroups. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section


namespace Crossed

variable {D : Type*} [DivisionRing D] {G : Type*} [Group G] (C : Crossed G D)
    {P : Subfield D} {X Y Z : Set G} {x y : D}

/-- The ambient ring is a right fraction presentation. -/
def Fractions : Prop :=
  ∀ x : D, ∃ a ∈ C.ring ⊤, a ≠ 0 ∧ x*a ∈ C.ring ⊤

/-- After multiplying numerator and denominator on the right by
one monomial, the component of the denominator in H is nonzero. -/
theorem adjusted (sep : C.Separated) (fr : C.Fractions) (H : Subgroup G) (x : D) :
    ∃ a ∈ C.ring H, a ≠ 0 ∧ ∃ b ∈ C.ring H, ∃ u ∈ C.part C.K (H : Set G)ᶜ,
      ∃ v ∈ C.part C.K (H : Set G)ᶜ, x*(a+u) = b+v := by
  obtain ⟨d,hd,hn,hp⟩ := fr x
  obtain ⟨g,hg⟩ := sep d hn
  have he : d * C.v g⁻¹ ∉ C.part C.K (H : Set G)ᶜ := by
    intro hh
    obtain ⟨r,hr,hr'⟩ := C.inv_index g⁻¹
    rw [inv_inv] at hr'
    have hne : r ≠ 0 := hr' ▸ mul_ne_zero (C.v g⁻¹).ne_zero (C.v g).ne_zero
    have hu : d * C.v g⁻¹ * C.v g ∈ C.part C.K {g}ᶜ := C.right_letter
      (X := (H : Set G)ᶜ) (fun i hi e => hi (by
        rw [show i = 1 from mul_right_cancel ((show i*g = g from e).trans (one_mul g).symm)]
        exact H.one_mem)) hh
    have ht := C.right_mul le_rfl hu (inv_mem hr)
    rw [mul_assoc d,hr',mul_inv_cancel_right₀ hne] at ht
    exact hg ht
  have h₀ : (C.v g⁻¹ : D) ∈ C.ring ⊤ := C.mem_v (Subgroup.mem_top _)
  obtain ⟨a,ha,u,hu,ea⟩ := C.split (H : Set G) (X := (⊤ : Subgroup G)) ((C.ring ⊤).mul_mem hd h₀)
  obtain ⟨b,hb,v,hv,eb⟩ := C.split (H : Set G) (X := (⊤ : Subgroup G)) ((C.ring ⊤).mul_mem hp h₀)
  exact ⟨a,ha,fun hz => he (by rw [ea,hz,zero_add]; exact hu),b,hb,u,hu,v,hv,by
    rw [← ea,← eb,mul_assoc]⟩

def RightFraction (H : Subgroup G) (x : D) : Prop := ∃ a ∈ C.ring H, a ≠ 0 ∧ x*a ∈ C.ring H

/-- Project any right common multiple equation onto H. -/
theorem ore (sep : C.Separated) (fr : C.Fractions) {H : Subgroup G} {y z : D}
    (hy : y ∈ C.ring H) (hz : z ∈ C.ring H) (hn : y ≠ 0) :
    ∃ a ∈ C.ring H, a ≠ 0 ∧ ∃ b ∈ C.ring H, z*a = y*b := by
  obtain ⟨a,ha,hh,b,hb,u,hu,v,hv,he⟩ := C.adjusted sep fr H (y⁻¹*z)
  have he' : z*a - y*b = y*v - z*u := by
    have ht := congrArg (y*·) he
    rw [← mul_assoc,mul_inv_cancel_left₀ hn,mul_add,mul_add] at ht
    rw [sub_eq_sub_iff_add_eq_add,ht,add_comm]
  refine ⟨a,ha,hh,b,hb,sub_eq_zero.mp (C.disjoint sep
    (X := H) (show z*a-y*b ∈ C.ring H from sub_mem (mul_mem hz ha) (mul_mem hy hb)) ?_)⟩
  rw [he']
  exact sub_mem (C.left_out H hy hv) (C.left_out H hz hu)

/-- Every element of the division closure is an ordinary right fraction.
This also handles the finite subgroups. -/
theorem fractions (sep : C.Separated) (fr : C.Fractions) {H : Subgroup G}
    (hx : x ∈ C.field H) : C.RightFraction H x := by
  induction hx using Subfield.closure_induction with
  | mem x hx => exact ⟨1,one_mem _,one_ne_zero,by rw [mul_one]; exact hx⟩
  | one => exact ⟨1,one_mem _,one_ne_zero,mul_mem (one_mem _) (one_mem _)⟩
  | neg x _ hx =>
    obtain ⟨a,ha,hn,he⟩ := hx
    exact ⟨a,ha,hn,by rw [neg_mul]; exact neg_mem he⟩
  | inv x _ hx =>
    obtain ⟨a,ha,hn,he⟩ := hx
    by_cases hz : x = 0
    · exact ⟨1,one_mem _,one_ne_zero,by rw [hz,inv_zero,zero_mul]; exact zero_mem _⟩
    exact ⟨x*a,he,mul_ne_zero hz hn,by rw [inv_mul_cancel_left₀ hz]; exact ha⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,hn,he⟩ := hx
    obtain ⟨b,hb,hm,hf⟩ := hy
    obtain ⟨p,hp,hq,q,hq',hr⟩ := C.ore sep fr ha hb hn
    refine ⟨b*p,mul_mem hb hp,mul_ne_zero hm hq,?_⟩
    rw [add_mul,← mul_assoc y,hr,← mul_assoc x]
    exact add_mem (mul_mem he hq') (mul_mem hf hp)
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha,hn,he⟩ := hx
    obtain ⟨b,hb,hm,hf⟩ := hy
    obtain ⟨p,hp,hq,q,hq',hr⟩ := C.ore sep fr ha hf hn
    refine ⟨b*p,mul_mem hb hp,mul_ne_zero hm hq,?_⟩
    rw [mul_assoc,← mul_assoc y,hr,← mul_assoc]
    exact mul_mem he hq'

theorem group_field (sep : C.Separated) (fr : C.Fractions) (H : Subgroup G) :
    C.groupOf (C.field H) (C.base_field H) = H := by
  refine le_antisymm ?_ (C.group_le_field _)
  intro g hg
  by_contra hn
  obtain ⟨a,ha,hne,he⟩ := C.fractions sep fr (show (C.v g : D) ∈ C.field H from hg)
  have hu : (C.v g : D) ∈ C.part C.K (H : Set G)ᶜ := C.mem_v hn
  exact mul_ne_zero (C.v g).ne_zero hne (C.disjoint sep he (C.right_out H hu ha))


/-- The different cosets have independent contributions, in the form
needed in lines 1129–1137. A relation with a nonzero component at the
identity would give an intertwiner in the centralizer of K. -/
theorem outside_zero (hc : centralizer (C.K : Set D) ≤ C.K) (hp : C.K ≤ P)
    (hs : X ⊆ (C.groupOf P hp : Set G)ᶜ) (hx : x ∈ C.part P X) (hm : x ∈ P) : x = 0 := by
  obtain ⟨Y,hy,hy',hx'⟩ := C.finite_support hx
  replace hs := hy'.trans hs
  clear hy' hx
  induction Y,hy using Set.Finite.induction_on generalizing x with
  | empty => exact C.empty hx'
  | @insert g Y _ _ ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := C.take_one hx'
    have hu := (Set.subset_insert _ _).trans hs
    by_cases hz : a = 0
    · rw [hz,zero_mul,zero_add] at hm ⊢
      exact ih hm hb hu
    let r := a⁻¹*(a*C.v g+b)
    have hr : r ∈ P := mul_mem (inv_mem ha) hm
    have he (w) (hw : w ∈ C.K) : r*w = ad (C.v g) w * r := by
      let c := ad (C.v g) w
      have hh : c ∈ P := hp (C.stable _ _ hw)
      have hd : (C.v g : D)*w = c*C.v g := (ad_eq_iff ..).mp rfl
      apply sub_eq_zero.mp
      apply ih (P.sub_mem (P.mul_mem hr (hp hw)) (P.mul_mem hh hr)) _ hu
      have ht := C.left_mul (P.inv_mem ha) hb
      have h' : r = (C.v g : D)+a⁻¹*b := by unfold r; rw [mul_add,inv_mul_cancel_left₀ hz]
      rw [h',add_mul,mul_add,hd,add_sub_add_left_eq_sub]
      exact sub_mem (C.right_mul hp ht hw) (C.left_mul hh ht)
    let d := (↑(C.v g)⁻¹ : D) * r
    have hd : d ∈ C.K := by
      apply hc
      apply mem_centralizer.mpr
      intro w hw
      change w * (↑(C.v g)⁻¹*r) = ↑(C.v g)⁻¹*r*w
      rw [mul_assoc (↑(C.v g)⁻¹ : D),he w hw,ad_apply,
        mul_assoc (C.v g : D),mul_assoc (C.v g : D),Units.inv_mul_cancel_left,mul_assoc]
    by_contra hn
    have hr' : r ≠ 0 := mul_ne_zero (inv_ne_zero hz) hn
    apply hs (Set.mem_insert _ _)
    change (C.v g : D) ∈ P
    have hh := P.mul_mem hr (P.inv_mem (hp hd))
    unfold d at hh
    rwa [mul_inv_rev,Units.val_inv_eq_inv_val,inv_inv,mul_inv_cancel_left₀ hr'] at hh

theorem field_group (sep : C.Separated) (fr : C.Fractions)
    (hc : centralizer (C.K : Set D) ≤ C.K) (P : Subfield D) (hp : C.K ≤ P) :
    C.field (C.groupOf P hp) = P := by
  refine le_antisymm (C.field_le (h := hp) le_rfl) ?_
  intro x hx
  let H := C.groupOf P hp
  obtain ⟨a,ha,hn,b,hb,u,hu,v,hv,he⟩ := C.adjusted sep fr H x
  have hr : C.ring H ≤ P.toSubring := C.parts_le (h := hp) le_rfl
  have hh : v-x*u ∈ C.part P (H : Set G)ᶜ :=
    sub_mem (C.mono hp Set.Subset.rfl hv) (C.left_mul hx (C.mono hp Set.Subset.rfl hu))
  have he' : x*a-b = v-x*u := by
    rw [sub_eq_sub_iff_add_eq_add,← mul_add,he,add_comm]
  have hz : x*a = b := sub_eq_zero.mp
    (C.outside_zero hc hp Set.Subset.rfl (he'.symm ▸ hh) (P.sub_mem (P.mul_mem hx (hr ha)) (hr hb)))
  have ht := (C.field H).mul_mem (Subfield.subset_closure hb)
    ((C.field H).inv_mem (Subfield.subset_closure ha))
  rwa [← hz,mul_inv_cancel_right₀ hn] at ht

/-- The full order isomorphism in `thm:fields`, with explicit
inverse and without any finiteness hypothesis on the subgroup. -/
def correspondence (sep : C.Separated) (fr : C.Fractions)
    (hc : centralizer (C.K : Set D) ≤ C.K) :
    Subgroup G ≃o Set.Ici C.K where
  toFun H := ⟨C.field H,C.base_field H⟩
  invFun P := C.groupOf P.val P.prop
  left_inv H := C.group_field sep fr H
  right_inv P := Subtype.ext (C.field_group sep fr hc P.val P.prop)
  map_rel_iff' := by
    intro H J
    change C.field H ≤ C.field J ↔ H ≤ J
    refine ⟨fun h => ?_,fun h => C.field_le (h := C.base_field J)
      (h.trans (C.group_le_field J))⟩
    rw [← C.group_field sep fr J]
    exact fun g hg => h (C.group_le_field H hg)

end Crossed
end
end FreeCenter
