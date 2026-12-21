module

public import FreeCenter.Intermediate.Signs

/-! All automorphisms fixing E arise from the two independent signs,
`thm:fields`(c), lines 1145–1148. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


theorem scalar_sign (hc : centralizer (Set.range T.inE) = (algebraMap k T.D).fieldRange)
    (f : T.fixing) (x : T.Dˣ) (hs : x^2 = T.cD)
    (hx : ∀ a, ad x (T.inE a) ∈ T.Esub) :
    ∃ a : Signs k, f.val x = algebraMap k T.D (signVal a) * x := by
  have hm : (x : T.D)⁻¹ * f.val x ∈ centralizer (Set.range T.inE) := by
    apply mem_centralizer.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := RingHom.mem_fieldRange.mp (hx a)
    have h : (x : T.D)*T.inE a = T.inE b*x := (ad_eq_iff ..).mp hb.symm
    have hh := congrArg f.val h
    rw [map_mul,map_mul,f.prop,f.prop] at hh
    apply mul_left_cancel₀ x.ne_zero
    rw [← mul_assoc,h,mul_assoc (T.inE b),mul_inv_cancel_left₀ x.ne_zero,
      ← mul_assoc (x : T.D) _ (T.inE a),mul_inv_cancel_left₀ x.ne_zero,hh]
  rw [hc] at hm
  obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp hm
  have he : f.val x = algebraMap k T.D a * x :=
    (inv_mul_eq_iff_eq_mul₀ x.ne_zero).mp ha.symm |>.trans (Algebra.commutes a _).symm
  have hsq : (x : T.D)*(x : T.D) = T.inE T.c := by rw [← Units.val_mul,← pow_two,hs]; rfl
  have h₂ : a^2 = 1 := by
    apply (algebraMap k T.D).injective
    apply mul_right_cancel₀ (mul_ne_zero x.ne_zero x.ne_zero)
    have hh := congrArg f.val hsq
    rw [map_mul,he,f.prop,← hsq] at hh
    have hc' : Commute (algebraMap k T.D a) (x : T.D) := Algebra.commutes _ _
    rw [map_pow,map_one,one_mul,← pow_two (x : T.D),← hc'.mul_pow,pow_two,pow_two]
    exact hh
  have hn : a ≠ 0 := by intro e; simp [e] at h₂
  exact ⟨⟨Units.mk0 a hn,h₂⟩,he⟩

variable (h : DifferenceClosed T.σ)
def signsMap : (Signs k × Signs k) →* T.fixing where
  toFun p := (T.signed_aut h p.1 p.2).choose
  map_one' := by
    let a := (T.signed_aut h 1 1).choose
    have he := (T.signed_aut h 1 1).choose_spec
    have hh : a.val.toRingHom = RingHom.id _ := by
      apply T.ext_D
      · exact a.prop
      · exact he.1.trans (by rw [show signVal (1 : Signs k) = 1 from rfl,map_one,one_mul]; rfl)
      · exact he.2.trans (by rw [show signVal (1 : Signs k) = 1 from rfl,map_one,one_mul]; rfl)
    exact Subtype.ext (RingEquiv.ext fun x => DFunLike.congr_fun hh x)
  map_mul' p q := by
    let a := (T.signed_aut h p.1 p.2).choose
    let b := (T.signed_aut h q.1 q.2).choose
    let c := (T.signed_aut h (p.1*q.1) (p.2*q.2)).choose
    have ha := (T.signed_aut h p.1 p.2).choose_spec
    have hb := (T.signed_aut h q.1 q.2).choose_spec
    have hc := (T.signed_aut h (p.1*q.1) (p.2*q.2)).choose_spec
    have hz (x : k) : a.val (algebraMap k T.D x) = algebraMap k T.D x := by
      rw [← T.inE.commutes,a.prop]
    have he : c.val.toRingHom = a.val.toRingHom.comp b.val.toRingHom := by
      apply T.ext_D
      · intro x
        exact (c.prop x).trans ((congrArg a.val (b.prop x)).trans (a.prop x)).symm
      · refine hc.1.trans ?_
        change _ = a.val ((T.signed_aut h q.1 q.2).choose.val _)
        rw [hb.1,map_mul,hz,show a.val T.sD = _ from ha.1,signVal_mul,mul_comm (signVal p.1),
          map_mul,mul_assoc]
      · refine hc.2.trans ?_
        change _ = a.val ((T.signed_aut h q.1 q.2).choose.val _)
        rw [hb.2,map_mul,hz,show a.val (↑(T.tD*T.sD) : T.D) = _ from ha.2,
          signVal_mul,mul_comm (signVal p.2),map_mul,mul_assoc]
    exact Subtype.ext (RingEquiv.ext fun x => DFunLike.congr_fun he x)

theorem signsMap_apply (p) :
    (T.signsMap h p).val T.sD = algebraMap k T.D (signVal p.1) * T.sD ∧
    (T.signsMap h p).val (↑(T.tD*T.sD) : T.D) =
      algebraMap k T.D (signVal p.2) * (↑(T.tD*T.sD) : T.D) :=
  (T.signed_aut h p.1 p.2).choose_spec

theorem signsMap_bijective (hc : centralizer (Set.range T.inE) = (algebraMap k T.D).fieldRange) :
    Function.Bijective (T.signsMap h) := by
  constructor
  · intro p q he
    have hh := T.signsMap_apply h p
    rw [he] at hh
    have he' := T.signsMap_apply h q
    exact Prod.ext (signVal_injective ((algebraMap k T.D).injective
        ((Units.mul_left_inj _).mp (hh.1.symm.trans he'.1))))
      (signVal_injective ((algebraMap k T.D).injective
        ((Units.mul_left_inj _).mp (hh.2.symm.trans he'.2))))
  · intro f
    obtain ⟨a,ha⟩ := T.scalar_sign hc f T.sD T.sD_square (by
      intro x; rw [T.ad_s]; exact range_self _ _)
    obtain ⟨b,hb⟩ := T.scalar_sign hc f (T.tD*T.sD) T.s₁_square (by
      intro x; rw [ad_mul,T.ad_s,T.ad_t]; exact range_self _ _)
    let g := T.signsMap h (a,b)
    have hh := T.signsMap_apply h (a,b)
    have he : g.val.toRingHom = f.val.toRingHom :=
      T.ext_D (fun x => (g.prop x).trans (f.prop x).symm) (hh.1.trans ha.symm) (hh.2.trans hb.symm)
    exact ⟨(a,b),Subtype.ext (RingEquiv.ext fun x => DFunLike.congr_fun he x)⟩

end Twins

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits
variable (L : Limits I) [Nonempty ι]

/-- The two signs are the signs on s and ts. -/
def signs : (Signs k × Signs k) ≃* L.twins.fixing :=
  MulEquiv.ofBijective _ (L.twins.signsMap_bijective L.difference_closed L.centralizer_E)

/-- Equivalently, signs on t and on s are independently prescribed. -/
theorem arbitrary_signs (a b : Signs k) :
    ∃ f : L.twins.fixing, f.val L.twins.tD = algebraMap k L.twins.D (signVal a)*L.twins.tD ∧
      f.val L.twins.sD = algebraMap k L.twins.D (signVal b)*L.twins.sD := by
  obtain ⟨hs,ht⟩ := L.twins.signsMap_apply L.difference_closed (b,a*b)
  refine ⟨_,?_,hs⟩
  apply (Units.mul_left_inj L.twins.sD).mp
  rw [Units.val_mul,map_mul,hs,signVal_mul,map_mul] at ht
  apply mul_left_cancel₀ ((map_ne_zero_iff (algebraMap k L.twins.D)
    (algebraMap k L.twins.D).injective).mpr b.val.ne_zero)
  rw [← mul_assoc,Algebra.commutes,mul_assoc]
  refine ht.trans ?_
  rw [← mul_assoc,← mul_assoc,Algebra.commutes (signVal a) (algebraMap k L.twins.D (signVal b)),mul_assoc (algebraMap k L.twins.D (signVal b))
    (algebraMap k L.twins.D (signVal a))]
  rfl

theorem trivial_signs [CharP k 2] : Subsingleton L.twins.fixing :=
  L.signs.symm.injective.subsingleton

end Limits
end
end FreeCenter
