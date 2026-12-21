module

public import FreeCenter.Recovery.Compare

/-! Agreement on the overlap forces agreement of the two ring
embeddings in `prop:glue`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


variable {L : Type*} [DivisionRing L]

open Recovery

variable {T} {f g : T.D →+* L}

theorem ext_ring
    (hs : f T.sD = g T.sD) (ht : f T.tD = g T.tD)
    (he : ∀ a, f (T.inE a) = g (T.inE a)) : f = g := by
  apply T.fractions.hom_ext
  intro r
  induction r using T.R_induct with
  | ha a =>
    obtain ⟨⟨b,c⟩,rfl,_⟩ := T.repr₀ a
    change f (T.inA (T.f b+T.f c*T.s₀)) = g (T.inA (T.f b+T.f c*T.s₀))
    have hh : T.inA T.s₀ = (T.sD : T.D) := rfl
    simp only [map_add,map_mul,inA_base,hh,he,hs]
  | ht => exact ht
  | hadd a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | hmul a b ha hb => rw [map_mul,map_mul,map_mul,ha,hb]

theorem shared_ext (hc : ringCenter T.D ≤ T.Q)
    (h : ∀ x, T.SharedUnit x → Proportional f g x) : f = g := by
  have hs : f T.sD = g T.sD := (h _ T.shared_s).plus (h _ T.shared_plus_s)
    (fun hx => T.s_out (hc hx))
  have ht : f T.tD = g T.tD := by
    have hh := (h _ T.shared_ts).plus (h _ T.shared_plus_ts) (fun hx => T.ts_out (hc hx))
    rw [Units.val_mul,map_mul,map_mul,hs] at hh
    exact mul_right_cancel₀ ((map_ne_zero_iff g g.injective).mpr T.sD.ne_zero) hh
  have hu : f T.u = g T.u := by rw [u_val,map_add,map_add,map_one,map_one,ht]
  have hd : f (1-T.tD) = g (1-T.tD) := by rw [map_sub,map_sub,map_one,map_one,ht]
  have hn : (1 : T.D)-T.tD ≠ 0 := sub_ne_zero.mpr (fun e => T.minus.ne_zero
    (T.minus_val.trans (sub_eq_zero.mpr e.symm)))
  have hh {z : T.Dˣ} (hz : T.oddFamily z) : f z = g z := by
    have ha : T.sharedRatio z * (1-(T.tD : T.D))⁻¹ ∉ ringCenter T.D := by
      intro hx
      have := T.Q.mul_mem (hc hx) (T.Q.sub_mem (one_mem _) T.t_mem)
      rw [inv_mul_cancel_right₀ hn] at this
      exact hz.outside this
    have he := (h _ hz.shared).summand (h _ hz.inv.shared) hz.sum hd hn ha
    rw [hz.ratio_eq,map_sub,map_sub,map_one,map_one,sub_right_inj,map_mul,map_mul,hu,
      mul_right_inj' ((map_ne_zero_iff g g.injective).mpr T.u.ne_zero),map_inv₀,map_inv₀,
      inv_inj,map_add,map_add,map_one,map_one,add_right_inj] at he
    exact he
  apply ext_ring hs ht
  intro a
  by_cases ha : a = 0
  · simp [ha]
  let w := Units.mk0 _ ha
  have he := hh (z := T.inU w*T.sD) ⟨w,rfl⟩
  rw [Units.val_mul,map_mul,map_mul,hs] at he
  exact mul_right_cancel₀ ((map_ne_zero_iff g g.injective).mpr T.sD.ne_zero) he

end Twins
end
end FreeCenter
