module

public import FreeCenter.Intermediate.Correspondence

/-! The dihedral monomials of `thm:fields`, lines 1106–1116.
Mathlib uses sr i for s tⁱ, represented here by t⁻ⁱs. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

open DihedralGroup

abbrev Dih := DihedralGroup 0

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


def v : Dih → T.Dˣ
  | .r i => T.tD ^ (show ℤ from i)
  | .sr i => T.tD ^ (-(show ℤ from i)) * T.sD

theorem v_r (i : ZMod 0) : T.v (.r i) = T.tD ^ (show ℤ from i) := rfl
theorem v_sr (i : ZMod 0) : T.v (.sr i) = T.tD ^ (-(show ℤ from i))*T.sD := rfl
theorem v_flip (i : ℤ) : T.v (.sr (-i)) = T.tD ^ i*T.sD := by
  change T.tD ^ (- -i) * T.sD = _
  rw [neg_neg]

theorem s_pow (i : ℤ) : T.sD * T.tD^i = T.tD^(-i)*T.sD := by
  apply mul_inv_eq_iff_eq_mul.mp
  change MulAut.conj T.sD (T.tD^i) = _
  rw [map_zpow,T.sD_reflect,inv_zpow,zpow_neg]

theorem t_c : Commute T.tD T.cD := by
  apply Units.ext
  exact (ad_eq_iff ..).mp ((T.ad_t T.c).trans (congrArg _ T.fixed))

theorem v_mul (g h : Dih) :
    ∃ a : T.E, (T.v g : T.D)*T.v h = T.inE a * T.v (g*h) := by
  cases g with
  | r i =>
    refine ⟨1,?_⟩
    rw [map_one,one_mul,← Units.val_mul]
    apply congrArg
    cases h with
    | r j => rw [r_mul_r,v_r,v_r,v_r,← zpow_add]; rfl
    | sr j =>
      rw [r_mul_sr,v_r,v_sr,v_sr,← mul_assoc,← zpow_add]
      change ℤ at i j
      change T.tD ^ ((i : ℤ) + -j) * T.sD = T.tD ^ (-(j - i : ℤ)) * T.sD
      rw [neg_sub,sub_eq_add_neg]
  | sr i =>
    cases h with
    | r j =>
      refine ⟨1,?_⟩
      rw [map_one,one_mul,← Units.val_mul,sr_mul_r,v_sr,v_r,v_sr,mul_assoc,T.s_pow,
        ← mul_assoc,← zpow_add]
      change ℤ at i j
      change (↑(T.tD ^ (-(i : ℤ) + -j) * T.sD) : T.D) = ↑(T.tD ^ (-(i+j : ℤ)) * T.sD)
      rw [neg_add]
    | sr j =>
      refine ⟨T.c,?_⟩
      rw [← Units.val_mul,sr_mul_sr,v_sr,v_sr,v_r,mul_assoc,
        ← mul_assoc T.sD,T.s_pow,neg_neg,mul_assoc _ T.sD,← pow_two,T.sD_square,
        ← mul_assoc,← zpow_add,(T.t_c.zpow_left _).eq]
      change ℤ at i j
      change (↑(T.cD * T.tD ^ (-(i : ℤ) + j)) : T.D) = T.inE T.c * ↑(T.tD ^ (j-i : ℤ))
      rw [add_comm,← sub_eq_add_neg,Units.val_mul]
      rfl

def crossed : Crossed Dih T.D where
  K := T.inE.toRingHom.fieldRange
  v := T.v
  one := by rw [one_def,v_r]; exact zpow_zero _
  stable := by
    rintro (i | i) _ ⟨x,rfl⟩
    · exact RingHom.mem_fieldRange.mpr ⟨_,(T.ad_pow i x).symm⟩
    · rw [v_sr,ad_mul]
      exact RingHom.mem_fieldRange.mpr ⟨_,(congrArg (ad _) (T.ad_s x)).trans
        (T.ad_pow _ _)|>.symm⟩
  mul := fun g h => by
    obtain ⟨a,ha⟩ := T.v_mul g h
    exact ⟨_,range_self T.inE a,ha⟩

/-- The coefficient of an individual dihedral monomial. -/
def component : Dih → T.D →+ T.E
  | .r i => (Series.entry T i).comp ((AddMonoidHom.fst _ _).comp T.expansion)
  | .sr i => (Series.entry T (-(i : ℤ))).comp ((AddMonoidHom.snd _ _).comp T.expansion)

theorem expand_r (a : T.E) (i : ZMod 0) :
    T.expansion (T.inE a * T.v (.r i)) = (Series.single T i a,0) := by
  have he := T.expansion_apply (T.baseQ a * T.tQ^(show ℤ from i)) 0
  rw [Series.embed_single,map_zero,coordinates_single] at he
  rw [v_r,Units.val_zpow_eq_zpow_val]
  have h : T.Q.subtype (T.baseQ a*T.tQ^(show ℤ from i)) = T.inE a * (T.tD : T.D)^(show ℤ from i) := by
    rw [map_mul,map_zpow₀]; rfl
  rw [← h]
  exact he

theorem expand_sr (a : T.E) (i : ZMod 0) :
    T.expansion (T.inE a * T.v (.sr i)) = (0,Series.single T (-i) a) := by
  have he := T.expansion_apply 0 (T.baseQ a * T.tQ^(-(show ℤ from i)))
  rw [Series.embed_single,map_zero,coordinates_apply,Subfield.coe_zero,zero_add] at he
  rw [v_sr,Units.val_mul,Units.val_zpow_eq_zpow_val,← mul_assoc]
  have h : T.Q.subtype (T.baseQ a*T.tQ^(-(show ℤ from i))) = T.inE a * (T.tD : T.D)^(-(show ℤ from i)) := by
    rw [map_mul,map_zpow₀]; rfl
  rw [← h]
  exact he

theorem component_v (a : T.E) (g h : Dih) :
    T.component g (T.inE a * T.v h) = if g = h then a else 0 := by
  cases g <;> cases h <;> simp only [component,AddMonoidHom.comp_apply,expand_r,expand_sr,
    AddMonoidHom.fst_apply,AddMonoidHom.snd_apply,r.injEq,sr.injEq,reduceCtorEq,↓reduceIte]
  · exact Series.coeff_single T _ _ _
  · exact map_zero _
  · exact map_zero _
  · exact (Series.coeff_single T _ _ _).trans (if_congr neg_inj rfl rfl)


theorem component_zero {x : T.D} {S : Set Dih} (hx : x ∈ T.crossed.part T.crossed.K S)
    {g : Dih} (hg : g ∉ S) : T.component g x = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨j,hj,_,⟨a,rfl⟩,rfl⟩ := ht
    exact (T.component_v a g j).trans (ite_eq_right (fun he : g = j => hg (he.symm ▸ hj)))
  | zero => exact map_zero _
  | add s t _ _ hs ht => rw [map_add,hs,ht,add_zero]
  | neg s _ hs => rw [map_neg,hs,neg_zero]

theorem component_ext {x y : T.D} (h : ∀ i, T.component i x = T.component i y) : x = y := by
  apply T.expansion_injective
  apply Prod.ext
  · apply Series.ext
    intro n
    exact h (.r n)
  · apply Series.ext
    intro n
    have he := h (.sr (-n))
    change Series.coeff T _ (- -n) = Series.coeff T _ (- -n) at he
    rwa [neg_neg] at he

theorem separated : T.crossed.Separated := by
  intro x hx
  by_contra! h
  exact hx (T.component_ext (fun g => (T.component_zero (h g)
    (show g ∉ ({g} : Set Dih)ᶜ by simp)).trans (map_zero _).symm))

theorem total : T.crossed.ring ⊤ = T.ofR.range := by
  apply le_antisymm
  · intro x hx
    change x ∈ T.crossed.part T.crossed.K (⊤ : Subgroup Dih) at hx
    induction hx using AddSubgroup.closure_induction with
    | mem t ht =>
      obtain ⟨i,_,_,⟨a,rfl⟩,rfl⟩ := ht
      apply mul_mem (T.ofR.mem_range_self (T.i a))
      have he (m : ℤ) : (↑(T.tD ^ m) : T.D) ∈ T.ofR.range :=
        RingHom.mem_range.mpr ⟨_,congrArg Units.val (map_zpow T.inR T.t m)⟩
      cases i with
      | r j => exact he j
      | sr j => exact mul_mem (he (-(show ℤ from j))) (T.ofR.mem_range_self T.s)
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | neg x _ hx => exact neg_mem hx
  · have hp (x : T.Laurent) : T.poly x ∈ T.crossed.ring ⊤ := by
      induction x using SkewMonoidAlgebra.induction_on' with
      | single i a =>
        change T.poly (SkewMonoidAlgebra.single (Multiplicative.ofAdd i.toAdd) a) ∈ _
        rw [poly_single,← Units.val_zpow_eq_zpow_val]
        exact T.crossed.mem (g := .r i.toAdd) (Subgroup.mem_top _) (range_self T.inE a)
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    have hs : (T.sD : T.D) ∈ T.crossed.ring ⊤ := by
      have hh : (T.v (.sr 0) : T.D) ∈ T.crossed.ring ⊤ :=
        T.crossed.mem_v (Subgroup.mem_top _)
      change (↑(T.tD ^ (0 : ℤ)*T.sD) : T.D) ∈ T.crossed.ring ⊤ at hh
      rwa [zpow_zero,one_mul] at hh
    rintro _ ⟨a,rfl⟩
    obtain ⟨⟨p,q⟩,he,_⟩ := T.R_decomposition a
    rw [← he]
    exact add_mem (hp _) (mul_mem (hp _) hs)

theorem fraction_presentation : T.crossed.Fractions := by
  intro x
  obtain ⟨a,b,ha,hb⟩ := T.right_fractions x
  rw [T.total]
  exact ⟨_,T.ofR.mem_range_self a,(map_ne_zero_iff T.ofR T.full.injective).mpr ha,
    RingHom.mem_range.mpr ⟨b,hb.symm⟩⟩

theorem direct_sum (s : Finset Dih) (c : Dih → T.E)
    (h : ∑ g ∈ s, T.inE (c g)*T.v g = 0) :
    ∀ g ∈ s, c g = 0 := by
  intro g hg
  have he := congrArg (T.component g) h
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem g hg] at he
  · rwa [component_v,ite_eq_left rfl] at he
  · intro a _ ha
    rw [component_v,ite_eq_right ha.symm]


end Twins
end
end FreeCenter
