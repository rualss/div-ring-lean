module

public import FreeCenter.Module.Simple

/-! Surjectivity, finite kernel dimensions and the reversal of principal
ideals in `prop:module`(c), lines 875–881. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Module MulOpposite

theorem operator_apply (x : T.R) (a : T.A) : T.operator x a = x • a := rfl
theorem operator_mul (x y : T.R) (a : T.A) :
    T.operator (x*y) a = T.operator x (T.operator y a) := mul_smul _ _ _

theorem fixed_ker (a : T.A) : a ∈ (T.operator T.δ).ker ↔ a ∈ T.Δ := by
  rw [LinearMap.mem_ker,operator_apply,δ,sub_smul,one_smul,smul_t,sub_eq_zero]
  rfl

theorem additive_difference (h : DifferenceClosed T.σ) (a : T.E) :
    ∃ b : T.E, T.σ b - b = a := by
  let p := fun i : Fin (1+1) => if i = 0 then (-1 : T.E) else 1
  obtain ⟨b,hb⟩ := h 1 (by decide) p a (by simp [p])
  refine ⟨b,?_⟩
  rw [Fin.sum_univ_succ,Fin.sum_univ_one] at hb
  simpa [p,sub_eq_neg_add] using hb

theorem delta_surjective (h : DifferenceClosed T.σ) : Function.Surjective (T.operator T.δ) := by
  intro y
  obtain ⟨⟨a,b⟩,rfl⟩ := T.coords.surjective y
  obtain ⟨c,hc⟩ := T.additive_difference h a
  obtain ⟨d,hd⟩ := T.additive_difference h b
  refine ⟨T.coords (c,d),?_⟩
  rw [operator_apply,δ,sub_smul,one_smul,T.smul_t,T.shift_apply,← map_sub,Prod.mk_sub_mk,hc,hd]

/-- Package the exact dimension, including finiteness of the right
Δ-vector space. -/
def Nullity (r : T.R) (n : ℕ) :=
  Module.Finite T.Δᵐᵒᵖ (T.operator r).ker ∧ finrank T.Δᵐᵒᵖ (T.operator r).ker = n

theorem nullity_delta : T.Nullity T.δ 1 := by
  let f := LinearMap.toSpanSingleton T.Δᵐᵒᵖ T.A 1
  have he (d) : f d = d.unop.val := one_mul _
  have hi : Function.Injective f := by
    intro a b hab
    rw [he,he] at hab
    exact unop_injective (Subtype.ext hab)
  have hr : (T.operator T.δ).ker = f.range := by
    ext x
    rw [fixed_ker,LinearMap.mem_range]
    exact ⟨fun hx => ⟨op ⟨x,hx⟩,he _⟩,by rintro ⟨d,rfl⟩; rw [he]; exact d.unop.prop⟩
  rw [Nullity,hr,LinearMap.finrank_range_of_inj hi,Module.finrank_self]
  exact ⟨inferInstance,rfl⟩

theorem nullity_unit (u : T.Rˣ) : T.Nullity u 0 := by
  have he : (T.operator u).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot,injective_iff_map_eq_zero]
    exact fun x hx => by_contra fun hn => T.unit_smul_ne u hn hx
  rw [Nullity,he,finrank_bot]
  exact ⟨inferInstance,rfl⟩

theorem Nullity.mul {T : Twins.{u} k} {r s : T.R} {n m : ℕ}
    (hr : T.Nullity r n) (hs : T.Nullity s m) (he : Function.Surjective (T.operator s)) :
    T.Nullity (r*s) (n+m) := by
  let A := (T.operator r).ker
  let B := (T.operator s).ker
  let C := (T.operator (r*s)).ker
  have hb : B ≤ C := by
    intro x hx
    rw [LinearMap.mem_ker,T.operator_mul,LinearMap.mem_ker.mp hx,map_zero]
  let i := Submodule.inclusion hb
  let p := ((T.operator s).domRestrict C).codRestrict A (fun x =>
    LinearMap.mem_ker.mpr ((T.operator_mul _ _ _).symm.trans (LinearMap.mem_ker.mp x.prop)))
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y,hy⟩ := he x
    exact ⟨⟨y,LinearMap.mem_ker.mpr ((T.operator_mul _ _ _).trans
      ((congrArg (T.operator r) hy).trans (LinearMap.mem_ker.mp x.prop)))⟩,Subtype.ext hy⟩
  have h : Function.Exact i p := by
    intro x
    constructor
    · intro hx
      exact ⟨⟨x,LinearMap.mem_ker.mpr (congrArg Subtype.val hx)⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext (LinearMap.mem_ker.mp y.prop)
  let _ := hr.1
  let _ := hs.1
  have hh : Module.Finite T.Δᵐᵒᵖ C := Module.Finite.of_exact h hp
  have hf := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp,finrank_top,h.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hb)] at hf
  exact ⟨hh,hf.symm.trans (congrArg₂ (· + ·) hr.2 hs.2)⟩

theorem surj_unit (u : T.Rˣ) : Function.Surjective (T.operator u) :=
  fun x => ⟨(↑u⁻¹ : T.R) • x,by rw [operator_apply,← mul_smul,Units.mul_inv,one_smul]⟩

theorem surj_mul {x y : T.R} (hx : Function.Surjective (T.operator x))
    (hy : Function.Surjective (T.operator y)) : Function.Surjective (T.operator (x*y)) :=
  fun z => by
    obtain ⟨a,ha⟩ := hx z
    obtain ⟨b,hb⟩ := hy a
    exact ⟨b,by rw [operator_mul,hb,ha]⟩

theorem operator_properties (h : DifferenceClosed T.σ) {x : T.R} (hx : x ≠ 0) :
    Function.Surjective (T.operator x) ∧ T.Nullity x (T.alt.degree x) := by
  refine T.factor_induction h (C := fun x => Function.Surjective (T.operator x) ∧
    T.Nullity x (T.alt.degree x)) ?_ ?_ x hx
  · intro u
    rw [(T.alt.unit_iff u.ne_zero).mp u.isUnit]
    exact ⟨T.surj_unit u,T.nullity_unit u⟩
  · rintro u y hy ⟨he,hk⟩
    have hs := T.delta_surjective h
    rw [T.step_degree u hy,add_comm]
    exact ⟨T.surj_mul (T.surj_mul (T.surj_unit u) hs) he,
      ((T.nullity_unit u).mul T.nullity_delta hs).mul hk he⟩

theorem ideal_iff_kernel (h : DifferenceClosed T.σ) {x y : T.R} (hy : y ≠ 0) :
    Ideal.span {x} ≤ Ideal.span {y} ↔ (T.operator y).ker ≤ (T.operator x).ker := by
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton']
  constructor
  · rintro ⟨b,rfl⟩ z hz
    rw [LinearMap.mem_ker,operator_mul,LinearMap.mem_ker.mp hz,map_zero]
  · intro he
    obtain ⟨q,hq⟩ := T.alt.left_euclidean hy x
    by_cases hz : x-q*y = 0
    · exact ⟨q,(sub_eq_zero.mp hz).symm⟩
    have hl : (T.operator y).ker ≤ (T.operator (x-q*y)).ker := by
      intro z h
      rw [LinearMap.mem_ker,operator_apply,sub_smul,mul_smul,
        show y • z = 0 from h,show x • z = 0 from he h,smul_zero,sub_zero]
    obtain ⟨hm,hd⟩ := (T.operator_properties h hz).2
    have hh := Submodule.finrank_mono hl
    rw [hd,(T.operator_properties h hy).2.2] at hh
    exact False.elim ((hq.resolve_left hz).not_ge hh)

end Twins
end
end FreeCenter
