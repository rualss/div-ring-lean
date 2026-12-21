module

public import FreeCenter.UnitGeneration.Adjacent

/-! Generating the factor images in D and conjugating the two
odd translates in `lem:commutant`, lines 912–916. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace UnitValue

variable {D : Type*} [DivisionRing D] {H : Subgroup Dˣ} {g : Dˣ} {x : D}

theorem conjugate (hx : UnitValue H x) (hg : g ∈ H) : UnitValue H (ad g x) := by
  rw [ad_apply']
  have hu := of_unit.mpr hg
  exact (hu.mul hx).mul hu.inv

theorem comap : UnitValue (H.comap (MulAut.conj g).toMonoidHom) x ↔ UnitValue H (ad g x) := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨MulAut.conj g a,ha,rfl⟩
  · rintro ⟨b,hb,he⟩
    let a := (MulAut.conj g).symm b
    have ha : MulAut.conj g a = b := (MulAut.conj g).apply_symm_apply _
    exact ⟨a,show MulAut.conj g a ∈ H from ha.symm ▸ hb,
      (ad g).injective ((congrArg Units.val ha).trans he)⟩

end UnitValue

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)

/-- Precisely the structural hypotheses from §4 used in §5. -/
structure Rich : Prop where
  diff : DifferenceClosed T.σ
  trans : Transcendental k (T.c : T.E)
  grA : GradedEC k T.GA
  grB : GradedEC k T.GB
  ecA : EC k T.A
  ecB : EC k T.B
  ecE : EC k T.E

variable {H : Subgroup T.Dˣ}

theorem from_A (h : T.Rich) {J : T.A} (ho : T.GA.Odd J) (ht : Transcendental k J)
    (he : ∀ a, T.inU a ∈ H) (hj : UnitValue H (1+T.inA J)) (x) : T.Aunits x ∈ H := by
  apply h.grA.bunits_map ho ht _ _ x
  · intro a ha
    obtain ⟨u,rfl⟩ := umap_range_iff.mp
      (show (a : T.A) ∈ T.f.toRingHom.fieldRange from T.even₀.symm ▸ (show (a : T.A) ∈ T.GA.even from ha))
    exact he _
  · apply UnitValue.of_unit.mp
    change UnitValue H (T.inA (1+J))
    rwa [map_add,map_one]

theorem from_B (h : T.Rich) {J : T.B} (ho : T.GB.Odd J) (ht : Transcendental k J)
    (he : ∀ a, T.inU a ∈ H) (hj : UnitValue H (1+T.inB J)) (x) : T.Bunits x ∈ H := by
  apply h.grB.bunits_map ho ht _ _ x
  · intro a ha
    obtain ⟨u,rfl⟩ := umap_range_iff.mp
      (show (a : T.B) ∈ T.g.toRingHom.fieldRange from T.even₁.symm ▸ (show (a : T.B) ∈ T.GB.even from ha))
    rw [Bunits_even]
    exact he _
  · apply UnitValue.of_unit.mp
    change UnitValue H (T.inB (1+J))
    rwa [map_add,map_one]

theorem s₁_val : T.inB T.s₁ = (↑(T.tD*T.sD) : T.D) := congrArg Units.val T.s₁_eq

theorem contain_R (ha : ∀ a, T.Aunits a ∈ H) (hb : ∀ b, T.Bunits b ∈ H) (x) :
    T.inR x ∈ H := by
  have he : H.comap T.inR = ⊤ := T.generates_units _ ha hb
  exact (show x ∈ H.comap T.inR from he.symm ▸ Subgroup.mem_top x)

theorem from_even (h : T.Rich) (he : ∀ a, T.inU a ∈ H)
    (hs : UnitValue H (1+(T.sD : T.D))) (ht : UnitValue H (1+(↑(T.tD*T.sD) : T.D))) (x) :
    T.inR x ∈ H :=
  T.contain_R (T.from_A h T.odd₀ (T.trans₀ h.trans) he hs)
    (T.from_B h T.odd₁ (T.trans₁ h.trans) he (by rwa [T.s₁_val])) _

theorem plus_s (hr : ∀ a, T.inR a ∈ H) : UnitValue H (1+(T.sD : T.D)) := by
  let a := Units.mk0 _ T.odd₀.one_add_ne
  exact ⟨_,hr (T.j₀ a),by
    change T.inA (1+T.s₀) = _
    rw [map_add,map_one]
    rfl⟩

theorem plus_ts (hr : ∀ a, T.inR a ∈ H) : UnitValue H (1+(↑(T.tD*T.sD) : T.D)) := by
  let a := Units.mk0 _ T.odd₁.one_add_ne
  exact ⟨_,hr (T.j₁ a),by
    change T.inB (1+T.s₁) = _
    rw [map_add,map_one,T.s₁_val]⟩

theorem t_s : MulAut.conj T.tD T.sD = T.tD * (T.tD * T.sD) := by
  have hr : MulAut.conj T.sD T.tD⁻¹ = T.tD := by rw [map_inv,T.sD_reflect,inv_inv]
  rw [MulAut.conj_apply,mul_assoc, mul_inv_eq_iff_eq_mul.mp hr]

theorem u_ts : MulAut.conj T.u (T.tD*T.sD) = MulAut.conj T.tD T.sD := by
  rw [map_mul,T.u_s,T.t_s, MulAut.conj_apply T.u T.tD, T.u_t.mul_inv_cancel]

theorem inv_ts : MulAut.conj T.u⁻¹ (T.tD*T.sD) = T.sD := by
  rw [← T.u_s,← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply]

theorem inv_s : MulAut.conj T.u⁻¹ T.sD = MulAut.conj T.tD⁻¹ (T.tD*T.sD) := by
  apply (MulAut.conj T.u).injective
  rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply,
    ← MulAut.mul_apply,← map_mul,T.u_t.inv_right.eq,map_mul MulAut.conj,MulAut.mul_apply,T.u_ts,
    ← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply]

theorem conjugate_R (h : T.Rich) (hr : ∀ a, T.inR a ∈ H)
    (he : ∀ a, MulAut.conj T.u (T.inU a) ∈ H) (x) :
    MulAut.conj T.u (T.inR x) ∈ H := by
  apply T.from_even (H := H.comap (MulAut.conj T.u).toMonoidHom) h he _ _ x
  · rw [UnitValue.comap,map_add,map_one,ad_unit,T.u_s]
    exact T.plus_ts hr
  · rw [UnitValue.comap,map_add,map_one,ad_unit,T.u_ts,← ad_unit,← map_one (ad T.tD),← map_add]
    exact (T.plus_s hr).conjugate (hr T.t)

theorem inverse_R (h : T.Rich) (hr : ∀ a, T.inR a ∈ H)
    (he : ∀ a, MulAut.conj T.u⁻¹ (T.inU a) ∈ H) (x) :
    MulAut.conj T.u⁻¹ (T.inR x) ∈ H := by
  apply T.from_even (H := H.comap (MulAut.conj T.u⁻¹).toMonoidHom) h he _ _ x
  · rw [UnitValue.comap,map_add,map_one,ad_unit,T.inv_s,← ad_unit,← map_one (ad T.tD⁻¹),← map_add]
    exact (T.plus_ts hr).conjugate (inv_mem (hr T.t))
  · rw [UnitValue.comap,map_add,map_one,ad_unit,T.inv_ts]
    exact T.plus_s hr

end Twins

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

theorem Limits.rich (L : Limits I) [Nonempty ι] : L.twins.Rich := by
  have ht := (transcendental_map_iff L.base).mpr S.trans
  rw [← umap_val,L.base_c] at ht
  exact ⟨L.difference_closed,ht,L.graded₀,L.graded₁,L.limit₀.2.1,L.limit₁.2.1,L.limit₀.1⟩

end
end FreeCenter
