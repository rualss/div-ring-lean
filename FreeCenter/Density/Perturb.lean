module

public import FreeCenter.Density.Four

/-! The transvection of Step 1 in `thm:dense`. In companion
coordinates for 1+z the upper-right entry can be replaced by any
order-zero unit distinct from it. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Series Plane Filter Topology

theorem choose_unit (h : T.Rich) (p : T.Series) :
    ∃ r : T.Seriesˣ, ord (r : T.Series) = 0 ∧ (r : T.Series) ≠ p := by
  by_cases hp : p = 1
  · rw [hp]
    exact ⟨T.constUnit T.c,T.constUnit_order _,sub_ne_zero.mp (T.constUnit_ne
      (fun he => transcendental_not_scalar h.trans (he ▸ one_mem _)))⟩
  exact ⟨1,ord_one _,Ne.symm hp⟩

theorem companion_perturb (h : T.Rich) (p q : T.Series) :
    ∃ (b : T.Series) (B : T.MatUnits), b ≠ 0 ∧ B ∈ T.H ∧
      B.val = (!![0,p;1,q] - 1) + (up b).val := by
  obtain ⟨r,hr,hp⟩ := T.choose_unit h p
  refine ⟨(r : T.Series)-p,swap * (diag 1 r * up q),sub_ne_zero.mpr hp,?_,?_⟩
  · rw [mem_H,weight_swap_mul,weight_mul,weight_diag,weight_up,hr,Units.val_one,ord_one]
    rfl
  · simp [swap_val,diag_val,up_val,Matrix.one_fin_two]

theorem perturb_noncentral (h : T.Rich) (A : Mat T.Series) (ha : ¬Scalar (1+A)) :
    ∃ (x B : T.MatUnits), Transvection x ∧ x ≠ 1 ∧ B ∈ T.H ∧ B.val = A + x.val := by
  obtain ⟨u,p,q,hu⟩ := companion ha
  obtain ⟨b,B,hb,hm,he⟩ := T.companion_perturb h p q
  refine ⟨MulAut.conj u⁻¹ (up b),MulAut.conj u⁻¹ B,(Transvection.up b).conj _,?_,?_,?_⟩
  · intro hn
    have := (map_eq_one_iff _ (MulAut.conj u⁻¹).injective).mp hn
    apply hb
    simpa [up_val] using congrArg (fun x : T.MatUnits => x.val 0 1) this
  · rw [mem_H,weight_conj]
    exact hm
  · rw [← sim_unit,he,← hu,map_add,map_sub,sim_cancel,map_one,add_sub_cancel_left,sim_unit]

theorem perturb_scalar (a : k) (ha : a ≠ -1) :
    ∃ (x B : T.MatUnits), Transvection x ∧ x ≠ 1 ∧ B ∈ T.H ∧
      B.val = T.matrix (algebraMap k T.D a) + x.val := by
  have hn : a+1 ≠ 0 := by rwa [Ne,add_eq_zero_iff_eq_neg]
  let r := T.constUnit (Units.mk0 _ ((map_ne_zero_iff (algebraMap k T.E)
    (algebraMap k T.E).injective).mpr hn))
  have hr : ord (r : T.Series) = 0 := T.constUnit_order _
  have he : (r : T.Series) = T.seriesBase a + 1 := by
    change T.seriesBase (a+1) = _
    rw [map_add,map_one]
  refine ⟨up 1,diag r r * up ((↑r⁻¹ : T.Series) * 1),Transvection.up _,?_,?_,?_⟩
  · intro h
    simpa [up_val] using congrArg (fun x : T.MatUnits => x.val 0 1) h
  · exact mul_mem (T.diag_mem (by rw [hr,zero_add])) (T.up_mem _)
  · rw [triangular,he,T.matrix_scalar,up_val]
    simp

theorem perturb (h : T.Rich) (z : T.D) (hz : z ≠ -1)
    (hc : Scalar (T.matrix (1+z)) → 1+z ∈ (algebraMap k T.D).fieldRange) :
    ∃ (x B : T.MatUnits), Transvection x ∧ x ≠ 1 ∧ B ∈ T.H ∧
      B.val = T.matrix z + x.val := by
  by_cases hs : Scalar (T.matrix (1+z))
  · have hs' := sub_mem (hc hs) (one_mem _)
    rw [add_sub_cancel_left] at hs'
    obtain ⟨a,rfl⟩ := RingHom.mem_fieldRange.mp hs'
    exact T.perturb_scalar a (fun h => hz (by rw [h,map_neg,map_one]))
  rw [map_add,map_one] at hs
  exact T.perturb_noncentral h _ hs

end Twins
end
end FreeCenter
