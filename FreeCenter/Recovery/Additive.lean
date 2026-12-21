module

public import FreeCenter.Recovery.Normalize
public import Mathlib.Algebra.GroupWithZero.WithZero

/-! Extension by zero and full additivity, `prop:additive`.
A single generic z tests all three required sums. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


variable {L : Type w} [DivisionRing L]

open MulOpposite

variable {φ : Vˣ →* Lˣ} {m : Mobius k}

open Classical in
def extendZero (φ : Vˣ →* Lˣ) : V →*₀ L :=
  (WithZero.lift' ((Units.coeHom L).comp φ)).comp
    WithZero.withZeroUnitsEquiv.symm.toMonoidWithZeroHom

theorem extendZero_val (φ : Vˣ →* Lˣ) (x : Vˣ) :
    extendZero φ x = (φ x : L) := by
  classical
  rw [extendZero,MonoidWithZeroHom.comp_apply]
  change WithZero.lift' _ (WithZero.withZeroUnitsEquiv.symm (x : V)) = _
  rw [WithZero.withZeroUnitsEquiv_symm_apply_coe]
  rfl

theorem EC.three_ratios (h : EC k V) {t : Vˣ} (ht : TransUnit k t)
    {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a+b ≠ 0) :
    ∃ z : V, Transcendental k (a⁻¹*z) ∧ Transcendental k ((a+b)⁻¹*z) ∧
      Transcendental k (b⁻¹*(a+z)) := by
  let v : Fin 3 → Vˣ := ![Units.mk0 _ (inv_ne_zero ha),Units.mk0 _ (inv_ne_zero hc),
    Units.mk0 _ (inv_ne_zero hb)]
  let d : Fin 3 → V := ![0,0,b⁻¹*a]
  obtain ⟨z,hz⟩ := h.affine ht v d
  refine ⟨z,?_,?_,?_⟩
  · simpa [v,d] using hz 0
  · simpa [v,d] using hz 1
  · rw [mul_add,add_comm]
    exact hz 2

def ExtendsToRing (φ : Vˣ →* Lˣ) : Prop :=
  ∃ f : V →+* L, Function.Injective f ∧ (∀ x, f x = extendZero φ x) ∧
    ∀ x : Vˣ, f x = (φ x : L)

namespace Offset

variable (f : Offset k φ)
include f

theorem plus (h : EC k V) (hs : ScalarTest k φ) {x : V} (hx : Transcendental k x) :
    extendZero φ (1+x) = 1+extendZero φ x := by
  have hn : 1+x ≠ 0 := by
    intro he
    exact transcendental_not_scalar hx ((eq_neg_of_add_eq_zero_right he).symm ▸ neg_mem (one_mem _))
  have hh := f.maps_sum h hs (x := Units.mk0 _ hx.ne_zero) (y := Units.mk0 _ hn) hx rfl
  exact (extendZero_val φ (Units.mk0 _ hn)).trans (hh.trans
    (congrArg (1 + ·) (extendZero_val φ (Units.mk0 _ hx.ne_zero)).symm))

theorem add_of_ratio (h : EC k V) (hs : ScalarTest k φ) {a b : V} (ha : a ≠ 0)
    (ht : Transcendental k (a⁻¹*b)) :
    extendZero φ (a+b) = extendZero φ a + extendZero φ b := by
  have hn := (map_ne_zero (extendZero φ)).mpr ha
  have he : a+b = a*(1+a⁻¹*b) := by rw [mul_add,mul_one,mul_inv_cancel_left₀ ha]
  rw [he,map_mul,f.plus h hs ht,map_mul,map_inv₀,mul_add,mul_one,mul_inv_cancel_left₀ hn]

theorem additive (h : EC k V) (hs : ScalarTest k φ) {t : Vˣ} (ht : TransUnit k t) (a b : V) :
    extendZero φ (a+b) = extendZero φ a + extendZero φ b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hc : a+b = 0
  · have he : extendZero φ (-1) = -1 :=
      (extendZero_val φ (-1)).trans (congrArg Units.val (f.normalized_pair h hs ht).2)
    rw [hc,map_zero,eq_neg_of_add_eq_zero_right hc,← neg_one_mul a,map_mul,he,neg_one_mul,
      add_neg_cancel]
  obtain ⟨z,h₁,h₂,h₃⟩ := h.three_ratios ht ha hb hc
  apply add_right_cancel (b := extendZero φ z)
  rw [← f.add_of_ratio h hs hc h₂,add_comm a b,add_assoc,f.add_of_ratio h hs hb h₃,
    f.add_of_ratio h hs ha h₁]
  ac_rfl

end Offset

theorem AffineLaw.extends_to_ring (hl : AffineLaw k φ) (h : EC k V)
    (hs : ScalarTest k φ) {t : Vˣ} (ht : TransUnit k t) : ExtendsToRing φ := by
  obtain ⟨f⟩ := hl.offset
  let g : V →+* L := { extendZero φ with map_add' := f.additive h hs ht }
  exact ⟨g,g.injective,fun _ => rfl,extendZero_val φ⟩

end
end FreeCenter
