module

public import FreeCenter.Recovery.ShiftFraction

/-! Comparing proportional values of two ring embeddings on
noncentral entries in the intersection of unit groups. See
`prop:glue`, lines 1679–1694. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Recovery

variable {D L : Type*} [DivisionRing D] [DivisionRing L] {f g : D →+* L}


def Proportional (f g : D →+* L) (x : D) : Prop :=
  ∃ a ∈ ringCenter L, g x = a*f x

theorem Proportional.of_project {x : Dˣ}
    (h : project L (unitMap f x) = project L (unitMap g x)) :
    Proportional f g x := by
  let c := unitMap g x * (unitMap f x)⁻¹
  have hc : c ∈ (project L).ker := MonoidHom.mem_ker.mpr (by
    rw [show c = _ from rfl,map_mul,map_inv,h,mul_inv_cancel])
  refine ⟨c,?_,?_⟩
  · have := (mem_ker_project_iff L c).mp hc
    rw [← ringCenter_toSubring] at this
    exact this
  exact congrArg Units.val (inv_mul_cancel_right (unitMap g x) (unitMap f x)).symm

theorem noncentral_image (f : D →+* L) {x : D} (h : x ∉ ringCenter D) :
    f x ∉ ringCenter L := by
  intro hc
  apply h
  apply mem_ringCenter.mpr
  intro y
  exact f.injective (by rw [map_mul,map_mul,mem_ringCenter.mp hc])

theorem Proportional.plus {x : D} (h : Proportional f g x) (hp : Proportional f g (1+x))
    (hn : x ∉ ringCenter D) : f x = g x := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hb'⟩ := hp
  rw [map_add,map_one,map_add,map_one,he,mul_add,mul_one] at hb'
  have hu : (a-b)*f x = b-1 := by
    rw [sub_mul,sub_eq_sub_iff_add_eq_add,add_comm]
    exact hb'
  have hh : a = b := by
    by_contra heq
    have hc := (ringCenter L).mul_mem (inv_mem (sub_mem ha hb)) (sub_mem hb (one_mem _))
    rw [← hu,inv_mul_cancel_left₀ (sub_ne_zero.mpr heq)] at hc
    exact noncentral_image f hn hc
  subst a
  rw [sub_self,zero_mul,eq_comm,sub_eq_zero] at hu
  rw [he,hu,one_mul]

theorem Proportional.ratio {x d : D} (hx : Proportional f g x) (hd : f d = g d) :
    Proportional f g (x*d⁻¹) := by
  obtain ⟨a,ha,he⟩ := hx
  exact ⟨a,ha,by rw [map_mul,map_mul,map_inv₀,map_inv₀,he,hd,mul_assoc]⟩

theorem Proportional.summand {x y d : D} (hx : Proportional f g x) (hy : Proportional f g y)
    (hs : x+y = d) (hd : f d = g d) (hne : d ≠ 0) (hn : x*d⁻¹ ∉ ringCenter D) :
    f x = g x := by
  have he : x*d⁻¹ + y*d⁻¹ = 1 := by rw [← add_mul,hs,mul_inv_cancel₀ hne]
  have hy' : 1 + -(x*d⁻¹) = y*d⁻¹ := by rw [← he,add_right_comm,add_neg_cancel,zero_add]
  have hh : Proportional f g (-(x*d⁻¹)) := by
    obtain ⟨a,ha,h⟩ := hx.ratio hd
    exact ⟨a,ha,by rw [map_neg,map_neg,h,mul_neg]⟩
  have hu := hh.plus (by rw [hy']; exact hy.ratio hd) (fun h => hn (by
    simpa only [neg_neg] using neg_mem h))
  rw [map_neg,map_neg,neg_inj,map_mul,map_mul,map_inv₀,map_inv₀,hd] at hu
  exact mul_right_cancel₀ ((map_ne_zero_iff g g.injective).mpr (inv_ne_zero hne)) (by
    simpa only [map_inv₀,hd] using hu)

end Recovery
end
end FreeCenter
