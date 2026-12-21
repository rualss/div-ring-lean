module

public import FreeCenter.Recovery.Glue

/-! Independence of the two shared ratios over k and after
embedding over the center of the target (`prop:glue`, lines
1685–1692). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} {C : Type w} [Field k] [DivisionRing C] [Algebra k C]

variable {D L : Type*} [DivisionRing D] [DivisionRing L]

theorem ratio_independent (k : Type v) [Field k] [Algebra k D] {x y d : D}
    (hs : x+y = d) (hd : d ≠ 0) (hn : x*d⁻¹ ∉ ringCenter D) :
    LinearIndependent k ![x,y] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b hab
  rw [Algebra.smul_def,Algebra.smul_def] at hab
  have he : algebraMap k D (a-b) * x = -algebraMap k D b * d := by
    rw [← hs,map_sub,sub_mul,neg_mul,mul_add]
    rw [eq_neg_of_add_eq_zero_left hab]
    abel
  have ha : a = b := by
    by_contra h
    apply hn
    have hc (z : k) : algebraMap k D z ∈ ringCenter D :=
      mem_ringCenter.mpr fun w => (Algebra.commutes z w).symm
    have hne := (map_ne_zero_iff _ (algebraMap k D).injective).mpr (sub_ne_zero.mpr h)
    have hh := (ringCenter D).mul_mem (inv_mem (hc (a-b))) (neg_mem (hc b))
    rw [show -(algebraMap k D b) = algebraMap k D (a-b)*x*d⁻¹ from
      by rw [he,mul_inv_cancel_right₀ hd],← mul_assoc,inv_mul_cancel_left₀ hne] at hh
    exact hh
  subst a
  rw [← mul_add,hs] at hab
  have hh := (map_eq_zero_iff _ (algebraMap k D).injective).mp ((mul_eq_zero.mp hab).resolve_right hd)
  exact ⟨hh,hh⟩

namespace Model
variable (M : Model.{u,v,w} k C)

theorem ratio_pair {z : M.Dˣ} (hz : M.fields.oddFamily z) (f : M.D →+* L) :
    LinearIndependent k ![M.fields.sharedRatio z, M.fields.sharedRatio z⁻¹] ∧
    LinearIndependent (Subring.center L) ![f (M.fields.sharedRatio z),f (M.fields.sharedRatio z⁻¹)] := by
  have hd : (1:M.D)-M.fields.tD ≠ 0 := sub_ne_zero.mpr (fun e => M.fields.minus.ne_zero
    (M.fields.minus_val.trans (sub_eq_zero.mpr e.symm)))
  have hn : M.fields.sharedRatio z * (1-(M.fields.tD : M.D))⁻¹ ∉ ringCenter M.D := by
    intro h
    have hc : ringCenter M.D ≤ M.fields.Q := by
      rw [M.main.central]
      rintro _ ⟨a,rfl⟩
      exact M.fields.inE.commutes a ▸ M.fields.coeff_mem (algebraMap k M.E a)
    have hh := M.fields.Q.mul_mem (hc h) (M.fields.Q.sub_mem (one_mem _) M.fields.t_mem)
    rw [inv_mul_cancel_right₀ hd] at hh
    exact hz.outside hh
  refine ⟨ratio_independent k hz.sum hd hn,?_⟩
  apply ratio_independent _ ((map_add f _ _).symm.trans (congrArg f hz.sum))
    ((map_ne_zero_iff _ f.injective).mpr hd)
  simpa only [map_mul,map_inv₀] using Recovery.noncentral_image f hn


/-- For the first lift used in the comparison the image of the
source center is exactly the intersection with the target center. -/
theorem lift_center {p : M.N →* ProjectiveUnits L} (hp : M.scalarN ≤ p.ker)
    {f : M.D →+* L} (hf : M.fields.RingLift (p.comp M.ringN) f) :
    f.fieldRange ⊓ ringCenter L = ((algebraMap k M.D).fieldRange).map f := by
  apply le_antisymm
  · rintro _ ⟨⟨x,rfl⟩,hx⟩
    have hc : x ∈ ringCenter M.D :=
      Classical.byContradiction fun h => Recovery.noncentral_image f h hx
    exact ⟨_,M.main.central ▸ hc,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨f.mem_fieldRange_self x,?_⟩
  by_cases hn : x = 0
  · rw [hn,map_zero]; exact zero_mem _
  let a := Units.mk0 x hn
  have ha : a ∈ Scalars k M.D := hx
  let y : M.N := ⟨a,M.main.scalars ha⟩
  have hy : y ∈ M.scalarN := ha
  obtain ⟨r,hr⟩ := M.scalar_in_ring hy
  have he : project L (unitMap f a) = 1 := by
    have hh : M.fields.inR r = a := congrArg Subtype.val hr
    rw [← hh,hf,MonoidHom.comp_apply,hr]
    exact hp hy
  have hh := (mem_ker_project_iff L _).mp (MonoidHom.mem_ker.mpr he)
  rw [← ringCenter_toSubring] at hh
  exact hh

theorem projective_center (Φ : projectiveCommutator M.D →* ProjectiveUnits L)
    {f : M.D →+* L}
    (hf : M.fields.RingLift ((Φ.comp (derivedProject M.D)).comp M.ringN) f) :
    f.fieldRange ⊓ ringCenter L = ((algebraMap k M.D).fieldRange).map f := by
  apply M.lift_center _ hf
  intro x hx
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,(derivedProject_one _).mpr (M.unit_center.ge hx),
    map_one]

end Model
end
end FreeCenter
