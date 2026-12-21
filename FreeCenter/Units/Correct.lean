module

public import FreeCenter.Units.Moving

/-! The four-conjugate correction and factorization of N,
`thm:units`, Step 3 and part (a). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {G : Type*} [Group G]


theorem ConjugateLength.map {g x : G} {n : ℕ} (h : ConjugateLength g n x)
    {H : Type*} [Group H] (f : G →* H) : ConjugateLength (f g) n (f x) := by
  obtain ⟨l,hl,rfl,ha⟩ := h
  refine ⟨l.map f,by rwa [List.length_map],(map_list_prod _ _).symm,?_⟩
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  obtain ⟨t,ht⟩ := ha v hv
  refine ⟨f t,?_⟩
  rcases ht with rfl | rfl <;> simp only [MulAut.conj_apply,map_mul,map_inv,true_or,or_true]

namespace Twins
variable {k : Type v} [Field k] (T : Twins.{u} k)

abbrev scalarN : Subgroup T.N := (Scalars k T.D).subgroupOf T.N

theorem scalarN_mem (x : T.N) : x ∈ T.scalarN ↔ x.val ∈ Scalars k T.D := Iff.rfl

theorem scalarN_central : T.scalarN ≤ Subgroup.center T.N := by
  intro x hx
  obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp
    (show (x.val : T.D) ∈ (algebraMap k T.D).fieldRange from hx)
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Subtype.ext
  apply Units.ext
  change (y.val : T.D) * (x.val : T.D) = (x.val : T.D) * (y.val : T.D)
  rw [← ha,Algebra.commutes]

instance scalarN_normal : T.scalarN.Normal := by
  constructor
  intro n hn x
  rw [Subgroup.mem_center_iff.mp (T.scalarN_central hn) x,mul_inv_cancel_right]
  exact hn

theorem four_units (h : T.Rich) (ht : T.UnitTransitive) (ho : T.Observation)
    {x : T.N} (hx : x.val ∉ Scalars k T.D) (z : T.N) :
    ∃ b : T.N, ConjugateLength x 4 b ∧ (z*b).val ∈ T.inR.range := by
  obtain ⟨f,g,hf,hg,hd,he⟩ := T.zero_fraction h z
  let d := Units.mk0 _ ((map_ne_zero_iff T.ofR T.full.injective).mpr hg)
  let a := restrictConj T.N d⁻¹ x
  have ha : a.val ∉ Scalars k T.D := nonscalar_conj hx _
  obtain ⟨r,v,hr,hv⟩ := T.correct_kernel h ht ho hf hg hd ha
  have hh := hr.map (restrictConj T.N d)
  unfold a at hh
  rw [restrictConj_cancel] at hh
  refine ⟨_,hh,v,?_⟩
  apply Units.ext
  change T.ofR v = (z.val : T.D) * (↑(MulAut.conj d (T.inR r)) : T.D)
  rw [MulAut.conj_apply,Units.val_mul,Units.val_mul,T.inR_val,Units.val_inv_eq_inv_val,
    ← mul_assoc,← mul_assoc,Units.val_mk0,he,← map_mul,hv,map_mul,
    mul_inv_cancel_right₀ ((map_ne_zero_iff T.ofR T.full.injective).mpr hg)]

theorem product (h : T.Rich) (ht : T.UnitTransitive) (ho : T.Observation)
    (M : Subgroup T.N) [M.Normal] (hm : ¬ M ≤ T.scalarN) (z : T.N) :
    ∃ a ∈ M, ∃ r : T.Rˣ, z = a * T.inNR h r := by
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp hm
  obtain ⟨b,hb,r,hr⟩ := T.four_units h ht ho hn z⁻¹
  have he : T.inNR h r = z⁻¹*b := Subtype.ext hr
  exact ⟨b,hb.mem hx,r⁻¹,by rw [map_inv,he,mul_inv_rev,inv_inv,mul_inv_cancel_left]⟩

end Twins
end
end FreeCenter
