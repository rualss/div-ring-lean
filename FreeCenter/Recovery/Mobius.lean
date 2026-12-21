module

public import FreeCenter.Recovery.Sources
public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! Generators of a simple rational function field in a division
ring, `prop:mobius`. The rank formula for K(X) over K(f) gives
the two polynomial degree bounds. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

/-- A nonconstant fractional linear function, with a choice of coefficients. -/
structure Mobius (k : Type*) [Field k] where
  a : k
  b : k
  c : k
  d : k
  det : a*d ≠ b*c

namespace Mobius

variable {k V W : Type*} [Field k] [DivisionRing V] [Algebra k V] [DivisionRing W] [Algebra k W]


def lin (a b : k) (x : V) := algebraMap k V a * x + algebraMap k V b

def eval (m : Mobius k) (x : V) : V := lin m.a m.b x * (lin m.c m.d x)⁻¹

theorem lin_map (i : V →ₐ[k] W) (a b : k) (x : V) :
    i (lin a b x) = lin a b (i x) := by
  rw [lin,map_add,map_mul,i.commutes,i.commutes,lin]

theorem eval_map (m : Mobius k) (i : V →ₐ[k] W) (x : V) :
    i (m.eval x) = m.eval (i x) := by
  rw [eval,map_mul,map_inv₀,lin_map,lin_map,eval]

theorem lin_ne {x : V} (hx : Transcendental k x) {a b : k} (h : a = 0 → b ≠ 0) :
    lin a b x ≠ 0 := by
  intro he
  rw [lin,add_eq_zero_iff_eq_neg] at he
  by_cases ha : a = 0
  · have hb : algebraMap k V b = 0 := neg_eq_zero.mp (he.symm.trans (by rw [ha,map_zero,zero_mul]))
    exact h ha ((map_eq_zero_iff _ (algebraMap k V).injective).mp hb)
  have hn := (map_ne_zero_iff _ (algebraMap k V).injective).mpr ha
  exact transcendental_not_scalar hx (RingHom.mem_fieldRange.mpr
    ⟨a⁻¹ * -b,by rw [map_mul,map_inv₀,map_neg,← he,inv_mul_cancel_left₀ hn]⟩)

theorem top_ne (m : Mobius k) {x : V} (hx : Transcendental k x) : lin m.a m.b x ≠ 0 :=
  lin_ne hx fun h₁ h₂ => m.det (by rw [h₁,h₂,zero_mul,zero_mul])

theorem bottom_ne (m : Mobius k) {x : V} (hx : Transcendental k x) : lin m.c m.d x ≠ 0 :=
  lin_ne hx fun h₁ h₂ => m.det (by rw [h₁,h₂,mul_zero,mul_zero])

theorem eval_ne (m : Mobius k) {x : V} (hx : Transcendental k x) : m.eval x ≠ 0 :=
  mul_ne_zero (m.top_ne hx) (inv_ne_zero (m.bottom_ne hx))

section Rational

open Polynomial IntermediateField
open scoped IntermediateField

theorem affine_polynomial (p : Polynomial k) (h : p.natDegree ≤ 1) :
    ∃ a b, p = C a * X + C b := by
  rcases Nat.eq_zero_or_pos p.natDegree with he | hp
  · exact ⟨0,p.coeff 0,by rw [C_0,zero_mul,zero_add]; exact eq_C_of_natDegree_eq_zero he⟩
  have he : p.degree = 1 := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hp),show p.natDegree = 1 by omega]
    rfl
  exact ⟨_,_,eq_X_add_C_of_degree_eq_one he⟩

theorem det_ne {a b c d : k} (r : RatFunc k)
    (hr : ¬∃ e, r = RatFunc.C e)
    (hh : r = lin a b RatFunc.X * (lin c d RatFunc.X)⁻¹)
    (hn : lin c d (RatFunc.X : RatFunc k) ≠ 0) : a*d ≠ b*c := by
  intro he
  have hs : ∃ t, a = t*c ∧ b = t*d := by
    by_cases hc : c = 0
    · have hd : d ≠ 0 := fun h => hn (by simp [lin,hc,h])
      rw [hc,mul_zero] at he
      exact ⟨b*d⁻¹,by rw [(mul_eq_zero.mp he).resolve_right hd,hc,mul_zero],
        (inv_mul_cancel_right₀ hd _).symm⟩
    exact ⟨a*c⁻¹,(inv_mul_cancel_right₀ hc _).symm,by
      apply mul_right_cancel₀ hc
      rw [← he,mul_assoc,mul_comm d,← mul_assoc,inv_mul_cancel_right₀ hc]⟩
  obtain ⟨t,rfl,rfl⟩ := hs
  apply hr
  refine ⟨t,?_⟩
  have hl : lin (t*c) (t*d) (RatFunc.X : RatFunc k) = RatFunc.C t * lin c d RatFunc.X := by
    rw [lin,lin,map_mul,map_mul,mul_add,← mul_assoc]
    rfl
  rw [hh,hl,mul_inv_cancel_right₀ hn]

theorem rational (r : RatFunc k) (h : RatFunc.X ∈ generated k ({r} : Set (RatFunc k))) :
    ∃ m : Mobius k, m.eval RatFunc.X = r := by
  have hr : ¬∃ e, r = RatFunc.C e := by
    rintro ⟨e,rfl⟩
    apply transcendental_not_scalar (RatFunc.transcendental_X (K := k))
    exact (generated_le k).mpr
      ⟨(algebraMap k (RatFunc k)).mem_fieldRange_self,
       Set.singleton_subset_iff.mpr ⟨e,rfl⟩⟩ h
  have hx : RatFunc.X ∈ k⟮r⟯ := by
    have hm : generated k ({r} : Set (RatFunc k)) ≤ k⟮r⟯.toSubfield :=
      (generated_le k).mpr ⟨k⟮r⟯.algebraMap_mem,Set.singleton_subset_iff.mpr
        (mem_adjoin_simple_self _ _)⟩
    exact hm h
  have he : k⟮r⟯ = ⊤ := top_unique (RatFunc.adjoin_X (K := k) ▸ adjoin_simple_le_iff.mpr hx)
  have hd := r.finrank_eq_max_natDegree
  rw [he,IntermediateField.finrank_top] at hd
  obtain ⟨hn,hb⟩ := max_le_iff.mp hd.ge
  obtain ⟨a,b,ha⟩ := affine_polynomial _ hn
  obtain ⟨c,d,hc⟩ := affine_polynomial _ hb
  have hn' : algebraMap (Polynomial k) (RatFunc k) r.num = lin a b RatFunc.X := by
    rw [ha,map_add,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
    rfl
  have hd' : algebraMap (Polynomial k) (RatFunc k) r.denom = lin c d RatFunc.X := by
    rw [hc,map_add,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
    rfl
  have hnz : lin c d (RatFunc.X : RatFunc k) ≠ 0 := by
    rw [← hd']
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr r.denom_ne_zero
  have hf := r.num_div_denom
  rw [hn',hd',div_eq_mul_inv] at hf
  exact ⟨⟨a,b,c,d,det_ne _ hr hf.symm hnz⟩,hf⟩

end Rational

theorem generator {x y : V} (hx : Transcendental k x) (hy : y ∈ generated k {x})
    (hz : x ∈ generated k {y}) : ∃ m : Mobius k, m.eval x = y := by
  obtain ⟨f,hf⟩ := rational_embedding hx
  have hm : generated k {x} ≤ f.toRingHom.fieldRange := (generated_le k).mpr
    ⟨fun a => RingHom.mem_fieldRange.mpr ⟨_,(f.commutes a)⟩,
      Set.singleton_subset_iff.mpr ⟨_,hf⟩⟩
  obtain ⟨r,hr⟩ := RingHom.mem_fieldRange.mp (hm hy)
  change f r = y at hr
  subst y
  have he := generated_image f ({r} : Set (RatFunc k))
  rw [Set.image_singleton] at he
  rw [← he,Subfield.mem_map] at hz
  obtain ⟨u,hu,hu'⟩ := hz
  obtain rfl : u = RatFunc.X := f.toRingHom.injective (hu'.trans hf.symm)
  obtain ⟨m,hm⟩ := rational r hu
  exact ⟨m,by rw [← hf,← eval_map,hm]⟩


theorem trans_inv {x : V} (hx : Transcendental k x) : Transcendental k x⁻¹ :=
  (((free_singleton_iff k x).mpr hx).invert_some (fun _ => true)).transcendental ()

theorem trans_affine {x : V} (hx : Transcendental k x) (a b : k) (ha : a ≠ 0) :
    Transcendental k (algebraMap k V a * x + algebraMap k V b) := by
  have he := ((free_singleton_iff k x).mpr hx).affine (fun _ => a) (fun _ => 1)
    (fun _ => b) (fun _ => ha) (fun _ => one_ne_zero)
  have := he.transcendental ()
  rw [map_one,mul_one] at this
  exact this

theorem trans_add {x : V} (hx : Transcendental k x) (b : k) :
    Transcendental k (x + algebraMap k V b) := by
  simpa only [map_one,one_mul] using trans_affine hx 1 b one_ne_zero

section Reciprocal

open Polynomial

theorem reciprocal_cross (m : Mobius k) {s : k}
    (h : m.eval (RatFunc.X : RatFunc k)⁻¹ * RatFunc.X = RatFunc.C s * m.eval RatFunc.X) :
    (C m.b * X + C m.a)*X*(C m.c * X + C m.d) =
      C s*(C m.a*X+C m.b)*(C m.d*X+C m.c) := by
  apply RatFunc.algebraMap_injective k
  let z : RatFunc k := RatFunc.X
  have he (a b : k) : RatFunc.C b*z + RatFunc.C a = lin a b z⁻¹ * z := by
    change RatFunc.C b*z + RatFunc.C a = (RatFunc.C a*z⁻¹ + RatFunc.C b) * z
    rw [add_mul,inv_mul_cancel_right₀ RatFunc.X_ne_zero,add_comm]
  have hw (a b : k) : RatFunc.C a*z + RatFunc.C b = lin a b z := rfl
  simp only [map_mul,map_add,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  change (RatFunc.C m.b * z + RatFunc.C m.a) * z * (RatFunc.C m.c * z + RatFunc.C m.d) =
    RatFunc.C s * (RatFunc.C m.a * z + RatFunc.C m.b) * (RatFunc.C m.d * z + RatFunc.C m.c)
  rw [he m.a,he m.c,hw,hw]
  have h₀ : m.eval z * lin m.c m.d z = lin m.a m.b z :=
    inv_mul_cancel_right₀ (m.bottom_ne RatFunc.transcendental_X) _
  have h₁ : m.eval z⁻¹ * lin m.c m.d z⁻¹ = lin m.a m.b z⁻¹ :=
    inv_mul_cancel_right₀ (m.bottom_ne (trans_inv RatFunc.transcendental_X)) _
  rw [← h₁,← h₀]
  change m.eval z⁻¹ * z = _ at h
  calc
    _ = m.eval z⁻¹ * z * (lin m.c m.d z⁻¹ * z * lin m.c m.d z) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

theorem reciprocal_cases (m : Mobius k) {s : k} (hs : s ≠ 0)
    (h : m.eval (RatFunc.X : RatFunc k)⁻¹ * RatFunc.X = RatFunc.C s * m.eval RatFunc.X) :
    (m.c = 0 ∧ m.b ≠ 0) ∨ (m.b = 0 ∧ m.c ≠ 0) := by
  have he := congrArg (Polynomial.eval 0) (m.reciprocal_cross h)
  simp [hs] at he
  have hn (hb : m.b = 0) (hc : m.c = 0) : False := by
    have ha : m.a ≠ 0 := fun h => m.det (by simp [h,hb])
    have hd : m.d ≠ 0 := fun h => m.det (by simp [h,hb])
    have hh := congrArg (fun p : Polynomial k => p.coeff 1) (m.reciprocal_cross h)
    simp [hc,hb,← mul_assoc,Polynomial.coeff_mul_C,Polynomial.coeff_mul_X] at hh
    exact ha (hh.resolve_right hd)
  rcases he with hb|hc
  · exact Or.inr ⟨hb,hn hb⟩
  exact Or.inl ⟨hc,fun hb => hn hb hc⟩

end Reciprocal

end Mobius
end
end FreeCenter
