module

public import FreeCenter.ECCommutator
public import FreeCenter.Amalgam.WordGrowth

/-! The four-conjugate assertion `lem:ec`(b). An alternating product
of two nonscalar factor elements supplies the transcendental element.
The simultaneous conjugations are realized in extensions before a single
use of existential closure. -/

@[expose] public section

namespace FreeCenter

universe u

variable {V : Type u} [DivisionRing V] {k : Type*} [Field k] [Algebra k V]

theorem ad_map {W : Type*} [DivisionRing W] [Algebra k W] (i : V →ₐ[k] W) (u : Vˣ) (x : V) :
    i (ad u x) = ad (Units.map i.toRingHom.toMonoidHom u) (i x) := by
  rw [ad_apply', ad_apply', map_mul, map_mul, map_inv₀]
  rfl

theorem transcendental_conj_extension {x y : V}
    (hx : Transcendental k x) (hy : Transcendental k y) :
    ∃ (W : Type u) (_ : DivisionRing W) (_ : Algebra k W)
      (i : V →ₐ[k] W) (u : Wˣ), ad u (i x) = i y := by
  obtain ⟨a, ha⟩ := rational_embedding hx
  obtain ⟨b, hb⟩ := rational_embedding hy
  obtain ⟨W, _, _, i, v, hv⟩ := conj_extension a b
  exact ⟨W, inferInstance, inferInstance, i, v, by rw [← ha, hv, hb]⟩

/-- Choose d outside both the scalars and their left translate by b⁻¹.
This works even over a two-element field. -/
theorem avoid_two (K : Subfield V) {g : V} (hg : g ∉ K) (b : Vˣ) :
    ∃ d : V, d ∉ K ∧ (b : V) * d ∉ K := by
  by_cases hn : (b : V) * g ∈ K
  · have hb : (b : V) ∉ K := by
      intro he
      have := K.mul_mem (K.inv_mem he) hn
      rw [inv_mul_cancel_left₀ b.ne_zero] at this
      exact hg this
    refine ⟨g+1, ?_, ?_⟩
    · intro he
      exact hg (by simpa only [add_sub_cancel_right] using K.sub_mem he K.one_mem)
    · rw [mul_add, mul_one]
      intro he
      exact hb (by simpa only [add_sub_cancel_left] using K.sub_mem he hn)
  exact ⟨g, hg, hn⟩

/-- Three transcendental elements in one extension. The first is a
commutator and the other two are y and by. -/
theorem transcendental_commutator {g : V} (hg : g ∉ (algebraMap k V).fieldRange) (b : Vˣ) :
    ∃ (W : Type u) (_ : DivisionRing W) (_ : Algebra k W)
      (i : V →ₐ[k] W) (v : Wˣ) (y : W),
      Transcendental k (i g * ad v (i g⁻¹)) ∧ Transcendental k y ∧
        Transcendental k (i b * y) := by
  let K := (algebraMap k V).fieldRange
  have hn : g⁻¹ ∉ K := fun h => hg (by simpa only [inv_inv] using K.inv_mem h)
  obtain ⟨d, hd, he⟩ := avoid_two K hg b
  obtain ⟨U, _, _, l, r, h⟩ := Amalgam.alternating_extension (k := k) (A := V) (B := V)
  obtain ⟨W, _, _, j, v, hv⟩ := conj_extension l r
  refine ⟨W, inferInstance, inferInstance, j.comp l, v, j (l d * r g), ?_,
    (transcendental_map_iff j).mpr (h _ _ hd hg), ?_⟩
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, hv, ← map_mul, transcendental_map_iff]
    exact h _ _ hg hn
  · rw [AlgHom.comp_apply, ← map_mul, transcendental_map_iff, ← mul_assoc, ← map_mul]
    exact h _ _ he hg

/-- Before descent, four conjugates with signs +, −, +, −. -/
theorem four_in_extension {g : V} (hg : g ∉ (algebraMap k V).fieldRange) (b : Vˣ) :
    ∃ (W : Type u) (_ : DivisionRing W) (_ : Algebra k W)
      (i : V →ₐ[k] W) (p q r s : Wˣ),
      i b = ad p (i g) * ad q (i g⁻¹) * (ad r (i g) * ad s (i g⁻¹)) := by
  obtain ⟨U, _, _, j, v, y, hx, hy, hb⟩ := transcendental_commutator hg b
  obtain ⟨L, _, _, l, w, hw⟩ := transcendental_conj_extension hx hb
  obtain ⟨W, _, _, m, s, hs⟩ := transcendental_conj_extension
    ((transcendental_map_iff l).mpr hx) ((transcendental_map_iff l).mpr hy)
  let i := m.comp (l.comp j)
  let p := Units.map m.toRingHom.toMonoidHom w
  let t := Units.map m.toRingHom.toMonoidHom (Units.map l.toRingHom.toMonoidHom v)
  let z := m (l y)
  let a := i g * ad t (i g⁻¹)
  have he : a = m (l (j g * ad v (j g⁻¹))) := by
    rw [map_mul, ad_map, map_mul, ad_map]
    rfl
  have hp : ad p a = i b * z := by
    rw [he, ← ad_map, hw, map_mul, map_mul]
    rfl
  have hs' : ad s a = z := he ▸ hs
  have hz : z ≠ 0 := (map_ne_zero_iff _ m.toRingHom.injective).mpr
    ((map_ne_zero_iff _ l.toRingHom.injective).mpr hy.ne_zero)
  refine ⟨W, inferInstance, inferInstance, i, p, p*t, s*t, s, ?_⟩
  have he' : i b = ad p a * (ad s a)⁻¹ := by rw [hp, hs', mul_inv_cancel_right₀ hz]
  rw [he']
  unfold a
  rw [map_mul (ad p), map_mul (ad s), mul_inv_rev, ← map_inv₀ (ad s), ← map_inv₀ (ad s),
    ← map_inv₀ (ad t), ← map_inv₀ i, ← map_inv₀ i, inv_inv, ad_mul, ad_mul]

open Term

/-- Each pair of variables records a conjugating element and its inverse. -/
def fourSystem (g b : V) : System V (Fin 4 × Bool) :=
  let t (j : Fin 4) (a : V) := var (j, false) * param a * var (j, true)
  let e (j : Fin 4) : Term V (Fin 4 × Bool) × Term V (Fin 4 × Bool) :=
    (var (j, false) * var (j, true), 1)
  ⟨insert (param b, t 0 g * t 1 g⁻¹ * (t 2 g * t 3 g⁻¹)) (Set.range e),
    ∅, (Set.finite_range e).insert _, Set.finite_empty⟩

theorem fourSystem_iff {W : Type*} [DivisionRing W] (i : V →+* W) (g b : V) :
    (∃ x, (fourSystem g b).Solved i x) ↔
      ∃ p q r s : Wˣ, i b = ad p (i g) * ad q (i g⁻¹) * (ad r (i g) * ad s (i g⁻¹)) := by
  constructor
  · rintro ⟨x, hx, _⟩
    have hu (j : Fin 4) : x (j, false) * x (j, true) = 1 :=
      hx _ (Or.inr ⟨j, rfl⟩)
    let u (j : Fin 4) : Wˣ :=
      ⟨x (j, false), x (j, true), hu j, mul_eq_one_comm.mp (hu j)⟩
    exact ⟨u 0, u 1, u 2, u 3, hx _ (Or.inl rfl)⟩
  · rintro ⟨p, q, r, s, he⟩
    let u : Fin 4 → Wˣ := ![p, q, r, s]
    let x (v : Fin 4 × Bool) : W := if v.2 then ↑(u v.1)⁻¹ else u v.1
    refine ⟨x, ?_, ?_⟩
    · rintro _ (rfl | ⟨j, rfl⟩)
      · exact he
      · exact (u j).mul_inv
    · simp [fourSystem]

/-- `lem:ec`(b). The uniform bound is realized by four conjugates
in V itself with the displayed fixed signs, even when b = 1. -/
theorem EC.four_conjugates (h : EC k V) {g : V} (hg : g ∉ (algebraMap k V).fieldRange)
    (b : Vˣ) :
    ∃ p q r s : Vˣ, (b : V) = ad p g * ad q g⁻¹ * (ad r g * ad s g⁻¹) := by
  obtain ⟨W, _, _, i, p, q, r, s, he⟩ := four_in_extension hg b
  obtain ⟨x, hx⟩ := (fourSystem_iff i.toRingHom g (b : V)).mpr ⟨p, q, r, s, he⟩
  exact (fourSystem_iff (RingHom.id V) g b).mp (h.transfer _ (centralOver_algHom i) _ x hx)

/-- The same assertion in the unit group for descent to the quotient. -/
theorem EC.four_units (h : EC k V) {g : Vˣ} (hg : (g : V) ∉ (algebraMap k V).fieldRange)
    (b : Vˣ) :
    ∃ p q r s : Vˣ, b = MulAut.conj p g * MulAut.conj q g⁻¹ *
      (MulAut.conj r g * MulAut.conj s g⁻¹) := by
  obtain ⟨p, q, r, s, he⟩ := h.four_conjugates hg b
  rw [← Units.val_inv_eq_inv_val] at he
  exact ⟨p, q, r, s, Units.ext he⟩

end FreeCenter
