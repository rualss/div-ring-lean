module

public import FreeCenter.Stuth.Level

/-! If x acts by an outer automorphism, the simultaneous
normalizers centralize x+x⁻¹. Once that sum is central in D it
has to vanish. This is the trace calculation for `base:stuth`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Stuth

variable {D : Type*} [DivisionRing D] {K : Subfield D} {H : Subgroup Dˣ}
    {x y z g : Dˣ}


theorem one_plus_ne (hx : x ∉ inner K) : 1 + (x : D) ≠ 0 := by
  intro he
  apply hx
  apply own
  rw [mem_unitsOf,eq_neg_of_add_eq_zero_right he]
  exact neg_mem (one_mem _)

theorem one_plus_commutes {u : Dˣ} (hu : (u : D) = 1+x) (hc : Commute x g) : Commute u g := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,hu,add_mul,mul_add,one_mul,mul_one]
  exact congrArg ((g : D) + ·) (congrArg Units.val hc.eq)

theorem conjugate_trace (hd : MulAut.conj g⁻¹ x = x ∨ MulAut.conj g⁻¹ x = x⁻¹) :
    (g : D) * ((x : D) + (↑x⁻¹ : D)) = ((x : D) + (↑x⁻¹ : D)) * g := by
  have he : ad g⁻¹ ((x : D) + (↑x⁻¹ : D)) = (x : D) + (↑x⁻¹ : D) := by
    rw [map_add,ad_unit,ad_unit,map_inv (MulAut.conj g⁻¹) x]
    rcases hd with h|h
    · rw [h]
    rw [h,inv_inv,add_comm]
  have hh := congrArg (ad g) he
  rw [← ad_mul,mul_inv_cancel,ad_one] at hh
  exact (ad_eq_iff ..).mp hh.symm

theorem scalar_trace_zero (hx : x ∈ normalizer K) (ho : x ∉ inner K)
    (ht : (x : D) + (↑x⁻¹ : D) ∈ ringCenter D) :
    (x : D) + (↑x⁻¹ : D) = 0 := by
  by_contra hn
  let c := Units.mk0 _ hn
  have hc : c ∈ Subgroup.center Dˣ := by rw [← unitsOf_ringCenter]; exact ht
  have hcx : c*x ∈ normalizer K := by
    apply mul_mem _ hx
    apply (norm_iff (H := Subgroup.center Dˣ) (K := K)).mpr _ hc
    intro a ha b hb
    have hu : (a : D) ∈ ringCenter D := (unitsOf_ringCenter D).ge ha
    rw [(ad_eq_iff a b b).mpr (mem_ringCenter.mp hu _).symm]
    exact hb
  have he : (↑(c*x) : D) = (↑(x*x) : D)+1 := by
    rw [Units.val_mul,Units.val_mk0,add_mul,Units.inv_mul,Units.val_mul]
  have hh : c*x ∈ inner K := by
    by_cases hm : (↑(x*x) : D) ∈ K
    · exact own (show (↑(c*x) : D) ∈ K from he.symm ▸ add_mem hm (one_mem _))
    apply cent
    apply mem_centralizer.mpr
    intro a ha
    have h₀ := acts (mul_mem hx hx) ha
    have h₁ := acts hcx ha
    rw [ad_apply'] at h₀
    rw [ad_apply',he] at h₁
    rw [he,mul_add,add_mul,cartan_commute_of_notMem hm ha h₀ h₁,one_mul,mul_one]
  exact ho ((inner K).mul_mem_cancel_left (center hc) |>.mp hh)

variable {n : ℕ}

theorem square_of_outer (hs : GeneratesAt D n) (hl : Level n H) (h : H ≤ normalizer K)
    (hx : x ∈ normalizer K) (ho : x ∉ inner K)
    {w : Dˣ} (hw : w ∈ H) (hn : w ∉ Subgroup.center Dˣ) (hc : Commute x w) :
    (x : D)^2 = -1 := by
  let u := Units.mk0 _ (one_plus_ne ho)
  have he : generatedUnits (joinAt H u) = ⊤ := hs _ (hl.join u)
    (fun ht => hn (ht (mem_join hw (one_plus_commutes rfl hc))))
  have ht := central_of_generates he (a := (x : D) + (↑x⁻¹ : D)) (fun g hg =>
    conjugate_trace (dichotomy hx ho (h hg.1) (u := u) rfl (h hg.2)))
  have hh := congrArg (fun z : D => z*(x : D)) (scalar_trace_zero hx ho ht)
  simpa only [add_mul,Units.inv_mul,zero_mul,← sq,add_eq_zero_iff_eq_neg] using hh

end Stuth
end
end FreeCenter
