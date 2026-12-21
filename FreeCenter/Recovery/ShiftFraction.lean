module

public import FreeCenter.Recovery.Intersection

/-! The shared ratio h_z for every z = as, and the sum identity
of lines 1686–1694 in `prop:glue`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


variable {L : Type*} [DivisionRing L]

def oddFamily (z : T.Dˣ) := ∃ a : T.Eˣ, z = T.inU a*T.sD

theorem oddFamily.inv {T : Twins.{u} k} {z : T.Dˣ} (h : T.oddFamily z) :
    T.oddFamily z⁻¹ := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨T.c⁻¹ * umap T.τ.toAlgHom a⁻¹,?_⟩
  rw [map_mul,map_inv,← T.inU_reflect,map_inv,mul_inv_rev,MulAut.conj_apply,mul_assoc,
    inv_mul_cancel_right,show T.inU T.c = T.sD*T.sD from T.sD_square.symm.trans (pow_two _),
    mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem oddFamily.odd {T : Twins.{u} k} {z : T.Dˣ} (h : T.oddFamily z) :
    T.G.Odd z := by
  obtain ⟨a,rfl⟩ := h
  exact (T.even_E a).mul_odd T.odd_s

theorem oddFamily.unit_add {T : Twins.{u} k} {z : T.Dˣ} (h : T.oddFamily z) :
    UnitValue T.inR.range (1+(z : T.D)) := by
  have hn := h.odd.one_add_ne
  obtain ⟨a,rfl⟩ := h
  have he : T.inA (1+T.f a*T.s₀) = 1 + (↑(T.inU a*T.sD) : T.D) := by
    rw [map_add,map_one,map_mul]; rfl
  rw [← he] at hn ⊢
  exact T.unit_A (fun h => hn (h ▸ map_zero _))

theorem oddFamily.unit_sub {T : Twins.{u} k} {z : T.Dˣ} (h : T.oddFamily z) :
    UnitValue T.inR.range ((z : T.D)-T.tD) := by
  have hn : (z : T.D)-T.tD ≠ 0 := sub_ne_zero.mpr (fun he =>
    T.even_t.not_odd T.tD.ne_zero (he ▸ h.odd))
  obtain ⟨a,rfl⟩ := h
  have he : T.inB (T.g a*T.s₁-1) * T.tD = (↑(T.inU a*T.sD) : T.D) - T.tD := by
    rw [map_sub,map_mul,T.inB_base,map_one,sub_mul,one_mul]
    have hs : T.tD*T.sD*T.tD = T.sD := by
      have hh := T.sD_reflect
      rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hh
      rw [mul_assoc,hh,mul_inv_cancel_left]
    rw [show T.inB T.s₁ = (↑(T.tD*T.sD) : T.D) from congrArg Units.val T.s₁_eq,
      mul_assoc,← Units.val_mul,hs]
    rfl
  rw [← he] at hn ⊢
  exact (T.unit_B (x := T.g a*T.s₁-1) (fun h => left_ne_zero_of_mul hn (h ▸ map_zero _))).mul T.unit_t

def sharedRatio (z : T.Dˣ) := ((z : T.D)-T.tD)*(1+(z : T.D))⁻¹

variable {T} {z : T.Dˣ}

theorem oddFamily.ratio_eq (h : T.oddFamily z) :
    T.sharedRatio z = 1 - T.u*(1+(z : T.D))⁻¹ := by
  rw [sharedRatio,mul_inv_eq_iff_eq_mul₀ h.unit_add.ne,sub_mul,one_mul,
    inv_mul_cancel_right₀ h.unit_add.ne,u_val]
  abel

theorem oddFamily.shared (h : T.oddFamily z) : T.SharedUnit (T.sharedRatio z) := by
  refine ⟨h.unit_sub.mul h.unit_add.inv,?_⟩
  have he : ad T.u⁻¹ (T.sharedRatio z) =
      (1+(z : T.D))⁻¹ * ((z : T.D)-T.tD) := by
    rw [h.ratio_eq,ad_apply,inv_inv,mul_sub,mul_one,Units.inv_mul_cancel_left,sub_mul,
      Units.inv_mul,T.u_val]
    have hh : (z : T.D) - T.tD = 1+z-(1+T.tD) := by abel
    rw [hh,mul_sub,inv_mul_cancel₀ h.unit_add.ne]
  rw [he]
  exact h.unit_add.inv.mul h.unit_sub

theorem oddFamily.sum (h : T.oddFamily z) :
    T.sharedRatio z + T.sharedRatio z⁻¹ = 1-T.tD := by
  have he : (1+(z : T.D))⁻¹ + (1+(↑z⁻¹ : T.D))⁻¹ = 1 := by
    have hu : 1+(↑z⁻¹ : T.D) = (↑z⁻¹ : T.D)*(1+z) := by
      rw [mul_add,mul_one,Units.inv_mul,add_comm]
    rw [hu,mul_inv_rev,Units.val_inv_eq_inv_val,inv_inv]
    nth_rw 1 [← mul_one (1+(z : T.D))⁻¹]
    rw [← mul_add,inv_mul_cancel₀ h.unit_add.ne]
  rw [h.ratio_eq,h.inv.ratio_eq,sub_add_sub_comm,← mul_add,he,mul_one,T.u_val]
  abel

theorem oddFamily.outside (h : T.oddFamily z) : T.sharedRatio z ∉ T.Q := by
  intro he
  have hu : (T.u : T.D) ∈ T.Q := T.u_val.symm ▸ add_mem (one_mem T.Q) T.t_mem
  rw [h.ratio_eq] at he
  have hn := T.Q.mul_mem (T.Q.inv_mem hu) (T.Q.sub_mem (one_mem _) he)
  rw [sub_sub_cancel,inv_mul_cancel_left₀ T.u.ne_zero] at hn
  have ht := T.Q.sub_mem (T.Q.inv_mem hn) (one_mem _)
  rw [inv_inv,add_sub_cancel_left] at ht
  exact T.odd_out h.odd z.ne_zero ht

end Twins
end
end FreeCenter
