module

public import FreeCenter.Recovery.Powers

/-! Injectivity and the determination of the additive offset,
`prop:additive`, lines 1635–1647. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


variable {L : Type w} [DivisionRing L]

open MulOpposite

variable {φ : Vˣ →* Lˣ} {m : Mobius k}

structure Offset (k : Type v) [Field k] [Algebra k V] (φ : Vˣ →* Lˣ) where
  b : k
  ne : b ≠ 0
  c : Lˣ
  central : c ∈ Subgroup.center Lˣ
  formula : ∀ x : Vˣ, TransUnit k x →
    ∃ y : Vˣ, (y : V) = x + algebraMap k V b ∧ 1 + (φ x : L) = ↑(c*φ y)

theorem AffineLaw.offset (h : AffineLaw k φ) : Nonempty (Offset k φ) := by
  obtain ⟨b,hb,c,hc,h⟩ := h
  exact ⟨⟨b,hb,c,hc,h⟩⟩

namespace Offset

variable (f : Offset k φ)

theorem rigid {x : V} (hx : Transcendental k x) (a t : k)
    (he : algebraMap k V a * x + algebraMap k V f.b =
      algebraMap k V t * (x + algebraMap k V f.b)) :
    algebraMap k V a = 1 := by
  have hh : Mobius.lin (a-t) (f.b-t*f.b) x = 0 := by
    rw [Mobius.lin,map_sub,map_sub,map_mul,sub_mul,sub_add_sub_comm,sub_eq_zero,← mul_add,he]
  have ha : a = t := by
    by_contra hn
    exact Mobius.lin_ne hx (fun e => (hn (sub_eq_zero.mp e)).elim) hh
  subst t
  rw [mul_add,add_right_inj] at he
  exact mul_right_cancel₀ ((map_ne_zero_iff (algebraMap k V) (algebraMap k V).injective).mpr f.ne)
    (he.symm.trans (one_mul _).symm)

include f in
theorem injective (hs : ScalarTest k φ) {x : Vˣ} (hx : TransUnit k x) : Function.Injective φ := by
  apply (injective_iff_map_eq_one _).mpr
  intro u hu
  obtain ⟨a,ha,he⟩ := hs.reflect (show φ u = φ 1 by rw [hu,map_one])
  rw [Units.val_one,mul_one] at he
  have ht : TransUnit k (u*x) := by
    rw [TransUnit,Units.val_mul,he]
    simpa only [map_zero,add_zero] using Mobius.trans_affine hx a 0 ha
  obtain ⟨y,hy,hy'⟩ := f.formula _ hx
  obtain ⟨z,hz,hz'⟩ := f.formula _ ht
  rw [map_mul,hu,one_mul] at hz'
  have hg : φ z = φ y := mul_left_cancel (Units.ext (hz'.symm.trans hy'))
  obtain ⟨t,_,ht'⟩ := hs.reflect hg
  rw [hz,hy,Units.val_mul,he] at ht'
  exact Units.ext (he.trans (f.rigid hx _ _ ht'))

theorem one (hs : ScalarTest k φ) {x : Vˣ} (hx : TransUnit k x) : f.b = 1 := by
  obtain ⟨y,hy,he⟩ := f.formula _ hx
  obtain ⟨z,hz,hz'⟩ := f.formula _ hx.inv
  have hc : z*x = y := by
    apply f.injective hs hx
    apply mul_left_cancel (a := f.c)
    rw [map_mul,← mul_assoc]
    apply Units.ext
    rw [Units.val_mul,← he,← hz',map_inv,add_mul,one_mul,Units.inv_mul,add_comm]
  have he' := congrArg Units.val hc
  rw [Units.val_mul,hz,hy,add_mul,Units.inv_mul] at he'
  have hn : (x : V) - 1 ≠ 0 := sub_ne_zero.mpr fun h =>
    transcendental_not_scalar (show Transcendental k (x : V) from hx) (h.symm ▸ one_mem _)
  apply (algebraMap k V).injective
  apply mul_right_cancel₀ hn
  rw [map_one,one_mul,mul_sub,mul_one,sub_eq_sub_iff_add_eq_add,add_comm _ (1 : V),he']

theorem normalized (hs : ScalarTest k φ) {t : Vˣ} (ht : TransUnit k t) {x : Vˣ}
    (hx : TransUnit k x) :
    ∃ y : Vˣ, (y : V) = x + 1 ∧ 1 + (φ x : L) = ↑(f.c * φ y) := by
  have he := f.formula _ hx
  rw [f.one hs ht,map_one] at he
  exact he

end Offset

end
end FreeCenter
