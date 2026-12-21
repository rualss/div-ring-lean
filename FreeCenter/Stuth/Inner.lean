module

public import FreeCenter.Cartan

/-! Inner actions on a division subring, for `base:stuth`.
The units acting by inner automorphisms are exactly the products
of a unit in the subring and a unit in its centralizer. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Stuth

variable {D : Type*} [DivisionRing D] {K : Subfield D} {H : Subgroup Dˣ}
    {x y z g : Dˣ}


def normalizer (K : Subfield D) : Subgroup Dˣ where
  carrier := {u | ∀ t, ad u t ∈ K ↔ t ∈ K}
  one_mem' := fun t => by rw [ad_one]
  mul_mem' := by
    intro a b ha hb t
    rw [ad_mul,ha,hb]
  inv_mem' := by
    intro a ha t
    simpa only [← ad_mul,mul_inv_cancel,ad_one] using (ha (ad a⁻¹ t)).symm

theorem norm_iff : H ≤ normalizer K ↔ Normalizes H K := by
  constructor
  · intro h a ha t ht
    exact (h ha t).mpr ht
  intro h a ha t
  refine ⟨fun ht => ?_,h a ha t⟩
  have := h a⁻¹ (inv_mem ha) _ ht
  rwa [← ad_mul,inv_mul_cancel,ad_one] at this

theorem acts (hx : x ∈ normalizer K) {t : D} (ht : t ∈ K) : ad x t ∈ K := (hx t).mpr ht

theorem own_norm : unitsOf K ≤ normalizer K := by
  rw [norm_iff]
  intro a ha t ht
  rw [ad_apply']
  exact K.mul_mem (K.mul_mem ha ht) (K.inv_mem ha)

theorem central_commute (ha : x ∈ unitsOf K) (hb : y ∈ unitsOf (centralizer K)) :
    Commute x y := Units.ext (mem_centralizer.mp hb _ ha)

def inner (K : Subfield D) : Subgroup Dˣ where
  carrier := {u | ∃ a ∈ unitsOf K, ∃ b ∈ unitsOf (centralizer K), a*b = u}
  one_mem' := ⟨1,one_mem _,1,one_mem _,one_mul _⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨a*c,mul_mem ha hc,b*d,mul_mem hb hd,by
      rw [mul_assoc,← mul_assoc c,(central_commute hc hb).eq,mul_assoc,mul_assoc]⟩
  inv_mem' := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨a⁻¹,inv_mem ha,b⁻¹,inv_mem hb,by
      rw [(central_commute ha hb).eq,mul_inv_rev]⟩

theorem own : unitsOf K ≤ inner K :=
  fun a ha => ⟨a,ha,1,one_mem _,mul_one _⟩

theorem cent : unitsOf (centralizer K) ≤ inner K :=
  fun a ha => ⟨1,one_mem _,a,ha,one_mul _⟩

theorem center : Subgroup.center Dˣ ≤ inner K := by
  rw [← unitsOf_ringCenter]
  exact le_trans (unitsOf_mono (centralizer_anti (Set.subset_univ _))) cent

theorem moved (hx : x ∉ inner K) : ∃ t ∈ K, t ≠ ad x t := by
  by_contra! h
  apply hx
  apply cent
  exact mem_centralizer.mpr fun t ht => ((ad_eq_iff ..).mp (h t ht).symm).symm

theorem sum_normal (hx : x ∈ normalizer K) (hy : y ∈ normalizer K)
    (he : (y : D) = (x : D)+1) : x ∈ inner K := by
  by_cases h : (x : D) ∈ K
  · exact own h
  apply cent
  apply mem_centralizer.mpr
  intro a ha
  have h₀ := acts hx ha
  have h₁ := acts hy ha
  rw [ad_apply'] at h₀
  rw [ad_apply',he] at h₁
  exact (cartan_commute_of_notMem h ha h₀ h₁).symm

/-- A nonzero sum of two normalizers at relative position x
cannot be another normalizer if x acts non-innerly. -/
theorem two_terms (hx : x ∈ normalizer K) (ho : x ∉ inner K)
    (hy : y ∈ normalizer K) (hz : z ∈ normalizer K) {a b : D} (ha : a ∈ K) (hb : b ∈ K)
    (he : (z : D) = a*y + b*(↑(y*x) : D)) : a = 0 ∨ b = 0 := by
  by_contra! h
  let u := Units.mk0 _ h.1
  let v := Units.mk0 _ h.2
  have hu : u ∈ unitsOf K := ha
  have hv : v ∈ unitsOf K := hb
  let A := u*y
  let B := v*(y*x)
  have hA : A ∈ normalizer K := mul_mem (own_norm hu) hy
  have hB : B ∈ normalizer K := mul_mem (own_norm hv) (mul_mem hy hx)
  have hh : A⁻¹ * B ∈ inner K := by
    apply sum_normal (mul_mem (inv_mem hA) hB) (mul_mem (inv_mem hA) hz)
    rw [Units.val_mul,Units.val_mul,show (z : D) = (A : D) + B from he,
      mul_add,Units.inv_mul,add_comm]
  have hc : MulAut.conj y⁻¹ (u⁻¹*v) ∈ unitsOf K :=
    acts (inv_mem hy) (show (↑(u⁻¹*v) : D) ∈ K from mul_mem (inv_mem hu) hv)
  apply ho
  have hm := mul_mem (inv_mem (own hc)) hh
  have he' : A⁻¹ * B = MulAut.conj y⁻¹ (u⁻¹*v) * x := by
    simp only [A,B,mul_inv_rev,MulAut.conj_apply,inv_inv,mul_assoc]
  rwa [he',inv_mul_cancel_left] at hm

end Stuth
end
end FreeCenter
