module

public import FreeCenter.Recovery.Extend

/-! The two unit groups on their intersection in `prop:glue`,
lines 1679–1686. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


variable {L : Type*} [DivisionRing L]

def SharedUnit (x : T.D) :=
  UnitValue T.inR.range x ∧ UnitValue T.inR.range (ad T.u⁻¹ x)

theorem unit_A {x : T.A} (hx : x ≠ 0) : UnitValue T.inR.range (T.inA x) :=
  ⟨_,⟨T.j₀ (Units.mk0 x hx),rfl⟩,rfl⟩

theorem unit_B {x : T.B} (hx : x ≠ 0) : UnitValue T.inR.range (T.inB x) :=
  ⟨_,⟨T.j₁ (Units.mk0 x hx),rfl⟩,rfl⟩

theorem unit_s : UnitValue T.inR.range (T.sD : T.D) :=
  UnitValue.of_unit.mpr ⟨T.s,rfl⟩
theorem unit_t : UnitValue T.inR.range (T.tD : T.D) :=
  UnitValue.of_unit.mpr ⟨T.t,rfl⟩
theorem unit_ts : UnitValue T.inR.range (↑(T.tD*T.sD) : T.D) := T.unit_t.mul T.unit_s

theorem unit_plus_s : UnitValue T.inR.range (1+(T.sD : T.D)) := by
  have he := T.unit_A T.odd₀.one_add_ne
  rw [map_add,map_one] at he
  exact he

theorem unit_plus_ts : UnitValue T.inR.range (1+(↑(T.tD*T.sD) : T.D)) := by
  have he := T.unit_B T.odd₁.one_add_ne
  rw [map_add,map_one] at he
  rw [← T.s₁_eq]
  exact he

theorem back_ts : ad T.u⁻¹ (T.tD*T.sD : T.Dˣ) = T.sD := by
  rw [← T.u_s,← ad_unit,← ad_mul,inv_mul_cancel,ad_one]

theorem back_s : ad T.u⁻¹ (T.sD : T.D) = ad T.sD (T.tD*T.sD : T.Dˣ) := by
  have he : MulAut.conj T.u (MulAut.conj T.sD (T.tD*T.sD)) = T.sD := by
    rw [map_mul,T.sD_reflect,MulAut.conj_apply T.sD T.sD,mul_inv_cancel_right,
      map_mul,map_inv,T.u_s,show MulAut.conj T.u T.tD = T.tD from T.u_t.mul_inv_cancel,
      inv_mul_cancel_left]
  apply (ad T.u).injective
  rw [← ad_mul,mul_inv_cancel,ad_one,ad_unit,ad_unit,he]

theorem shared_s : T.SharedUnit T.sD := by
  refine ⟨T.unit_s,?_⟩
  rw [T.back_s]
  exact T.unit_ts.conjugate ⟨T.s,rfl⟩

theorem shared_plus_s : T.SharedUnit (1+(T.sD : T.D)) := by
  refine ⟨T.unit_plus_s,?_⟩
  rw [map_add,map_one,T.back_s,← map_one (ad T.sD),← map_add]
  exact T.unit_plus_ts.conjugate ⟨T.s,rfl⟩

theorem shared_ts : T.SharedUnit (↑(T.tD*T.sD) : T.D) :=
  ⟨T.unit_ts,by rw [T.back_ts]; exact T.unit_s⟩

theorem shared_plus_ts : T.SharedUnit (1+(↑(T.tD*T.sD) : T.D)) :=
  ⟨T.unit_plus_ts,by rw [map_add,map_one,T.back_ts]; exact T.unit_plus_s⟩

theorem odd_out {x : T.D} (hx : T.G.Odd x) (hn : x ≠ 0) : x ∉ T.Q :=
  fun h => (show T.G.Even x from T.even_Q h).not_odd hn hx

theorem s_out : (T.sD : T.D) ∉ T.Q := T.odd_out T.odd_s T.sD.ne_zero

theorem ts_out : (↑(T.tD*T.sD) : T.D) ∉ T.Q :=
  T.odd_out (T.even_t.mul_odd T.odd_s) (T.tD*T.sD).ne_zero

end Twins
end
end FreeCenter
