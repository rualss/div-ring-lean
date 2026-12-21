module

public import FreeCenter.Recovery.Offset

/-! Final normalization in `prop:additive`. A quadratic polynomial
over the target center detects both the scalar and the image of −1. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


variable {L : Type w} [DivisionRing L]

open MulOpposite

variable {φ : Vˣ →* Lˣ} {m : Mobius k}

theorem center_val {a : Lˣ} (ha : a ∈ Subgroup.center Lˣ) : (a : L) ∈ Subring.center L :=
  (mem_ker_project_iff L a).mp (by rwa [project,QuotientGroup.ker_mk'])

theorem normal_coeff {Y c e : L} (ht : Transcendental (Subring.center L) Y)
    (hc : c ∈ Subring.center L) (he : e ∈ Subring.center L)
    (h : (1+Y)*(1+e*Y) = c*(1+e*Y^2)) : c = 1 ∧ e = -1 := by
  have hh : (1-c) + (e+1)*Y + (e-c*e)*Y^2 = 0 := by
    have hu := sub_eq_zero.mpr h
    rw [add_mul,one_mul,mul_add,mul_one,← mul_assoc,Subring.mem_center_iff.mp he Y,
      mul_assoc,← sq,mul_add,mul_one,← mul_assoc] at hu
    rw [add_mul,one_mul,sub_mul,← hu]
    abel
  obtain ⟨ha,hb,_⟩ := quadratic_zero ht (sub_mem (one_mem _) hc) (add_mem he (one_mem _))
    (sub_mem he (mul_mem hc he)) hh
  exact ⟨(sub_eq_zero.mp ha).symm,eq_neg_of_add_eq_zero_left hb⟩

theorem TransUnit.neg {x : Vˣ} (hx : TransUnit k x) : TransUnit k (-x) := by
  rw [TransUnit,Units.val_neg]
  simpa only [map_neg,map_one,neg_mul,one_mul,map_zero,add_zero] using
    Mobius.trans_affine hx (-1) 0 (neg_ne_zero.mpr one_ne_zero)

theorem ScalarTest.sign (h : ScalarTest k φ) : φ (-1) ∈ Subgroup.center Lˣ :=
  (h _).mpr (show (-1 : Vˣ) ∈ Scalars k V from
    show (↑(-1 : Vˣ) : V) ∈ (algebraMap k V).fieldRange from
      by rw [Units.val_neg,Units.val_one]; exact neg_mem (one_mem _))

namespace Offset

variable (f : Offset k φ)

theorem identity (hs : ScalarTest k φ) {x : Vˣ} (hx : TransUnit k x) :
    (1+(φ x : L)) * (1+(φ (-1) : L)*φ x) =
      (f.c : L)*(1+(φ (-1) : L)*(φ x : L)^2) := by
  obtain ⟨a,ha,ha'⟩ := f.normalized hs hx hx
  obtain ⟨b,hb,hb'⟩ := f.normalized hs hx hx.neg
  obtain ⟨d,hd,hd'⟩ := f.normalized hs hx (hx.pow (n := 2) (by decide)).neg
  have he : a*b = d := by
    apply Units.ext
    rw [Units.val_mul,ha,hb,hd,Units.val_neg,Units.val_neg,Units.val_pow_eq_pow_val,
      add_mul,one_mul,mul_add,mul_one,mul_neg,sq]
    abel
  have hn (z : Vˣ) : (φ (-z) : L) = (φ (-1) : L) * (φ z : L) := by
    rw [← Units.val_mul,← map_mul,neg_mul,one_mul]
  rw [hn] at hb'
  rw [hn,map_pow,Units.val_pow_eq_pow_val] at hd'
  rw [ha',hb',hd',← Units.val_mul,← Units.val_mul,← he,map_mul,
    mul_assoc,← mul_assoc (φ a),Subgroup.mem_center_iff.mp f.central (φ a),mul_assoc]

theorem normalized_pair (h : EC k V) (hs : ScalarTest k φ) {x : Vˣ} (hx : TransUnit k x) :
    f.c = 1 ∧ φ (-1) = -1 := by
  obtain ⟨ha,hb⟩ := normal_coeff (hs.image_trans h hx) (center_val f.central)
    (center_val hs.sign) (f.identity hs hx)
  exact ⟨Units.ext ha,Units.ext hb⟩

include f in
theorem maps_sum (h : EC k V) (hs : ScalarTest k φ) {x y : Vˣ} (hx : TransUnit k x)
    (he : (y : V) = 1+x) : (φ y : L) = 1+φ x := by
  obtain ⟨a,ha,hb⟩ := f.normalized hs hx hx
  have hh : a = y := Units.ext (by rw [ha,he,add_comm])
  rw [hh,(f.normalized_pair h hs hx).1,one_mul] at hb
  exact hb.symm

end Offset
end
end FreeCenter
