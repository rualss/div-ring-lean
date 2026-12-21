module

public import FreeCenter.Recovery.Shared
public import FreeCenter.Recovery.Orientation

/-! The inverse-substitution identity and the two possible shapes
of the fractional-linear function in `prop:additive`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


variable {L : Type w} [DivisionRing L]

open MulOpposite

variable {φ : Vˣ →* Lˣ} {m : Mobius k}

def ScalarTest (k : Type v) [Field k] [Algebra k V] (φ : Vˣ →* Lˣ) :=
  ∀ x, φ x ∈ Subgroup.center Lˣ ↔ x ∈ Scalars k V

def invertLift (φ : Vˣ →* Lˣ) := (invOp L).toMonoidHom.comp φ

theorem ScalarTest.invert (h : ScalarTest k φ) : ScalarTest k (invertLift φ) :=
  fun x => (center_equiv (invOp L) (φ x)).trans (h x)

theorem ScalarTest.reflect {x y : Vˣ} (h : ScalarTest k φ) (he : φ x = φ y) :
    ∃ a : k, a ≠ 0 ∧ (x : V) = algebraMap k V a * y := by
  have ha := (h (x*y⁻¹)).mp (by rw [map_mul,map_inv,he,mul_inv_cancel]; exact one_mem _)
  obtain ⟨a,hx⟩ := RingHom.mem_fieldRange.mp (show (↑(x*y⁻¹) : V) ∈ (algebraMap k V).fieldRange from ha)
  have hn : a ≠ 0 := fun h => (x*y⁻¹).ne_zero (hx.symm.trans (h ▸ map_zero _))
  exact ⟨a,hn,by rw [hx,Units.val_mul,Units.inv_mul_cancel_right]⟩

theorem TransUnit.inv {x : Vˣ} (h : TransUnit k x) : TransUnit k x⁻¹ := by
  rw [TransUnit,Units.val_inv_eq_inv_val]
  exact Mobius.trans_inv h

theorem MobiusLaw.reciprocal (h : MobiusLaw m φ) (hs : ScalarTest k φ)
    {x : Vˣ} (ht : TransUnit k x) :
    ∃ a : k, a ≠ 0 ∧ m.eval (RatFunc.X : RatFunc k)⁻¹ * RatFunc.X =
      RatFunc.C a * m.eval RatFunc.X := by
  obtain ⟨l,_,hl⟩ := h
  obtain ⟨y,hy,he⟩ := hl x ht
  obtain ⟨z,hz,hz'⟩ := hl x⁻¹ ht.inv
  have hc : φ (z*x) = φ y := by
    apply mul_left_cancel (a := l)
    rw [map_mul,← mul_assoc]
    apply Units.ext
    rw [Units.val_mul,← he,← hz',map_inv,add_mul,one_mul,Units.inv_mul,add_comm]
  obtain ⟨a,ha,hh⟩ := hs.reflect hc
  rw [Units.val_mul,hz,hy,Units.val_inv_eq_inv_val] at hh
  obtain ⟨f,hf⟩ := rational_embedding (show Transcendental k (x : V) from ht)
  refine ⟨a,ha,f.toRingHom.injective ?_⟩
  change f (_*_) = f (algebraMap k (RatFunc k) a * _)
  rw [map_mul,map_mul,m.eval_map,m.eval_map,map_inv₀,hf,f.commutes]
  exact hh

theorem MobiusLaw.cases (h : MobiusLaw m φ) (hs : ScalarTest k φ)
    {x : Vˣ} (ht : TransUnit k x) :
    (m.c = 0 ∧ m.b ≠ 0) ∨ (m.b = 0 ∧ m.c ≠ 0) := by
  obtain ⟨_,ha,he⟩ := h.reciprocal hs ht
  exact m.reciprocal_cases ha he

namespace Mobius

theorem corner (m : Mobius k) (h : m.b*m.c = 0) : m.a ≠ 0 ∧ m.d ≠ 0 :=
  mul_ne_zero_iff.mp (h ▸ m.det)

theorem shape {a b d : k} (ha : a ≠ 0) (x : V) :
    lin a b x * (algebraMap k V d)⁻¹ =
      algebraMap k V (a*d⁻¹) * (x+algebraMap k V (a⁻¹*b)) := by
  have hl : lin a b x = algebraMap k V a * (x+algebraMap k V (a⁻¹*b)) := by
    rw [lin,mul_add,← map_mul,mul_inv_cancel_left₀ ha]
  rw [hl,map_mul (algebraMap k V) a d⁻¹,← map_inv₀,mul_assoc,mul_assoc]
  rw [Algebra.commutes d⁻¹]

theorem direct_shape (m : Mobius k) (hc : m.c = 0) (x : V) :
    m.eval x = algebraMap k V (m.a*m.d⁻¹) * (x+algebraMap k V (m.a⁻¹*m.b)) := by
  rw [eval,show lin m.c m.d x = algebraMap k V m.d by simp [lin,hc]]
  exact shape (m.corner (by rw [hc,mul_zero])).1 x

theorem inverse_shape (m : Mobius k) (hb : m.b = 0) (hc : m.c ≠ 0) (x : Vˣ) :
    (m.eval (x : V))⁻¹ * x =
      algebraMap k V (m.c*m.a⁻¹) * ((x : V)+algebraMap k V (m.c⁻¹*m.d)) := by
  rw [← shape hc,eval,mul_inv_rev,inv_inv,show lin m.a m.b (x : V) =
    algebraMap k V m.a * x by simp [lin,hb],mul_inv_rev,mul_assoc,mul_assoc,
    ← map_inv₀,Algebra.commutes m.a⁻¹,inv_mul_cancel_left₀ x.ne_zero]

end Mobius

/-- The nonzero offset and scalar are fixed over all transcendental
arguments. -/
def AffineLaw (k : Type v) [Field k] [Algebra k V] (φ : Vˣ →* Lˣ) :=
  ∃ b : k, b ≠ 0 ∧ ∃ c ∈ Subgroup.center Lˣ, ∀ x : Vˣ, TransUnit k x →
    ∃ y : Vˣ, (y : V) = x + algebraMap k V b ∧ 1 + (φ x : L) = ↑(c*φ y)

theorem affine_of_scale (hs : ScalarTest k φ) {a b : k} (ha : a ≠ 0) (hb : b ≠ 0)
    {c : Lˣ} (hc : c ∈ Subgroup.center Lˣ)
    (h : ∀ x : Vˣ, TransUnit k x → ∃ y : Vˣ,
      (y : V) = algebraMap k V a * ((x : V)+algebraMap k V b) ∧ 1+(φ x : L) = ↑(c*φ y)) :
    AffineLaw k φ := by
  let u := Units.mk0 _ ((map_ne_zero_iff (algebraMap k V) (algebraMap k V).injective).mpr ha)
  have he : φ u ∈ Subgroup.center Lˣ := (hs u).mpr (RingHom.mem_fieldRange.mpr ⟨a,rfl⟩)
  refine ⟨b,hb,c*φ u,mul_mem hc he,fun x hx => ?_⟩
  obtain ⟨y,hy,h'⟩ := h x hx
  refine ⟨u⁻¹*y,?_,?_⟩
  · rw [Units.val_mul,hy]
    exact Units.inv_mul_cancel_left u _
  · rw [mul_assoc,← map_mul,mul_inv_cancel_left,h']

theorem MobiusLaw.direct (h : MobiusLaw m φ) (hs : ScalarTest k φ)
    (hc : m.c = 0) (hb : m.b ≠ 0) : AffineLaw k φ := by
  obtain ⟨a,d⟩ := m.corner (by rw [hc,mul_zero])
  obtain ⟨l,hl,H⟩ := h
  refine affine_of_scale hs (mul_ne_zero a (inv_ne_zero d)) (mul_ne_zero (inv_ne_zero a) hb)
    hl (fun x hx => ?_)
  obtain ⟨y,hy,he⟩ := H x hx
  exact ⟨y,hy.trans (m.direct_shape hc _),he⟩

theorem MobiusLaw.reverse (h : MobiusLaw m φ) (hs : ScalarTest k φ)
    (hb : m.b = 0) (hc : m.c ≠ 0) : AffineLaw k (invertLift φ) := by
  obtain ⟨a,d⟩ := m.corner (by rw [hb,zero_mul])
  obtain ⟨l,hl,H⟩ := h
  have hl' : invOp L l⁻¹ ∈ Subgroup.center (Lᵐᵒᵖ)ˣ := (center_equiv ..).mpr (inv_mem hl)
  refine affine_of_scale hs.invert (mul_ne_zero hc (inv_ne_zero a)) (mul_ne_zero (inv_ne_zero hc) d)
    hl' (fun x hx => ?_)
  obtain ⟨y,hy,he⟩ := H x hx
  refine ⟨y⁻¹*x,by rw [Units.val_mul,Units.val_inv_eq_inv_val,hy,m.inverse_shape hb hc],?_⟩
  change 1 + (invOp L (φ x)).val = (invOp L l⁻¹ * invOp L (φ _)).val
  rw [← map_mul,invOp_val,invOp_val,map_mul,map_inv,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv]
  apply unop_injective
  rw [unop_add,unop_one,unop_op,unop_op,mul_assoc,Subgroup.mem_center_iff.mp hl (φ y),
    Units.val_mul,← he,mul_add,mul_one,Units.inv_mul,add_comm]

end
end FreeCenter
