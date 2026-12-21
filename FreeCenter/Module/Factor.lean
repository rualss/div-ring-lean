module

public import FreeCenter.Module.Polynomial

/-! The exact number of t−1 factors in `prop:module`(b).
Work with a cyclic quotient and remove a single factor at a time,
without assuming a classification of simple modules. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


def δ := (T.t : T.R) - 1
theorem delta_ne : T.δ ≠ 0 := sub_ne_zero.mpr T.t_ne_one
theorem delta_degree : T.alt.degree T.δ = 1 := T.degree_t_sub_one

theorem delta_nonunit : ¬ IsUnit T.δ := by
  rw [T.alt.unit_iff T.delta_ne,T.delta_degree]
  decide

theorem delta_left (b : T.R) : b*T.δ ≠ 1 := by
  intro he
  have hn : b ≠ 0 := fun h => by simp [h] at he
  have := congrArg T.alt.degree he
  rw [T.alt.degree_mul hn T.delta_ne,T.delta_degree,T.alt.degree_one] at this
  omega

variable {V : Type*} [AddCommGroup V] [Module T.R V]

theorem unit_smul_ne (u : T.Rˣ) {v : V} (hv : v ≠ 0) : (u : T.R) • v ≠ 0 := by
  intro he
  apply hv
  simpa only [← mul_smul,Units.inv_mul,one_smul,smul_zero] using
    congrArg (fun x : V => (↑u⁻¹ : T.R) • x) he

/-- A nonzero vector killed by a polynomial yields a nonzero vector
killed by t−1. The ambient module need not be simple. -/
theorem killed_by_delta (h : DifferenceClosed T.σ) (n) (p : ℕ → T.E) (hn : p n ≠ 0)
    (v : V) (hv : v ≠ 0) (he : T.evalPoly n p • v = 0) :
    ∃ w : V, w ≠ 0 ∧ T.δ • w = 0 := by
  induction n generalizing p v with
  | zero =>
    rw [poly_zero] at he
    exact False.elim (T.unit_smul_ne (T.j (Units.mk0 _ hn)) hv he)
  | succ n ih =>
    by_cases hz : p 0 = 0
    · rw [poly_shift _ _ _ hz,mul_smul] at he
      exact ih (fun i => p (i+1)) hn _ (T.unit_smul_ne T.t hv) he
    obtain ⟨g,q,hq,hf⟩ := T.peel_polynomial h n p hz hn
    let u := T.j g
    let w := (↑u⁻¹ : T.R) • v
    have hw : w ≠ 0 := T.unit_smul_ne _ hv
    by_cases h₁ : T.δ • w = 0
    · exact ⟨w,hw,h₁⟩
    refine ih q hq _ h₁ ?_
    change T.evalPoly _ _ • (((T.t : T.R)-1) • w) = _
    rw [← mul_smul,← hf,mul_smul]
    change T.evalPoly _ _ • ((u : T.R) • ((↑u⁻¹ : T.R) • v)) = _
    rw [← mul_smul (u : T.R),Units.mul_inv,one_smul,he]

/-- Every proper principal quotient has a nonzero t-fixed vector. -/
theorem fixed_quotient (h : DifferenceClosed T.σ) {x : T.R} (hx : x ≠ 0) (hu : ¬IsUnit x) :
    ∃ y : T.R, y ∉ Ideal.span {x} ∧ T.δ*y ∈ Ideal.span {x} := by
  let I := Ideal.span {x}
  let v := I.mkQ 1
  have hv : v ≠ 0 := by
    intro he
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero I).mp he)
    have hn : a ≠ 0 := fun h => by simp [h] at ha
    have := congrArg T.alt.degree ha
    rw [T.alt.degree_mul hn hx,T.alt.degree_one] at this
    exact hu ((T.alt.unit_iff hx).mpr (by omega))
  obtain ⟨n,p,hp,hm⟩ := T.polynomial_multiple hx
  have he : T.evalPoly n p • v = 0 := by
    rw [show v = I.mkQ 1 from rfl,← map_smul,smul_eq_mul,mul_one]
    exact (Submodule.Quotient.mk_eq_zero I).mpr hm
  obtain ⟨w,hw,hf⟩ := T.killed_by_delta h n p hp v hv he
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective I w
  exact ⟨y,fun hy => hw ((Submodule.Quotient.mk_eq_zero I).mpr hy),
    (Submodule.Quotient.mk_eq_zero I).mp hf⟩

/-- Reduce a t-fixed vector to a short representative. The equation
then has a unit as the only possible leading factor. -/
theorem remove_delta (h : DifferenceClosed T.σ) {x : T.R} (hx : x ≠ 0) (hu : ¬IsUnit x) :
    ∃ (u : T.Rˣ) (y : T.R), y ≠ 0 ∧ T.alt.degree x = T.alt.degree y + 1 ∧ x = u*T.δ*y := by
  obtain ⟨z,hz,hf⟩ := T.fixed_quotient h hx hu
  obtain ⟨a,ha⟩ := T.alt.left_euclidean hx z
  let y := z-a*x
  have hy : y ≠ 0 := fun he => hz (Ideal.mem_span_singleton'.mpr ⟨a,(sub_eq_zero.mp he).symm⟩)
  have hd : T.alt.degree y < T.alt.degree x := ha.resolve_left hy
  have hm : T.δ*y ∈ Ideal.span {x} := by
    rw [show y = z-a*x from rfl,mul_sub,← mul_assoc]
    exact sub_mem hf (Ideal.mem_span_singleton'.mpr ⟨_,rfl⟩)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp hm
  have hn : b ≠ 0 := fun he => T.alt.mul_ne T.delta_ne hy
    (hb.symm.trans (by rw [he,zero_mul]))
  have he := congrArg T.alt.degree hb
  rw [T.alt.degree_mul hn hx,T.alt.degree_mul T.delta_ne hy,T.delta_degree] at he
  obtain ⟨u,rfl⟩ := (T.alt.unit_iff hn).mpr (by omega)
  exact ⟨u⁻¹,y,hy,by omega,by rw [mul_assoc,← hb,Units.inv_mul_cancel_left]⟩

/-- Recursion by the number of t−1 factors. -/
theorem factor_induction (h : DifferenceClosed T.σ) {C : T.R → Prop}
    (unit : ∀ u : T.Rˣ, C u)
    (step : ∀ (u : T.Rˣ) (y : T.R), y ≠ 0 → C y → C (u*T.δ*y))
    (x : T.R) (hx : x ≠ 0) : C x := by
  induction x using WellFounded.induction (measure T.alt.degree).wf with
  | h x ih =>
    by_cases hu : IsUnit x
    · obtain ⟨u,rfl⟩ := hu
      exact unit _
    obtain ⟨u,y,hy,hd,he⟩ := T.remove_delta h hx hu
    exact he.symm ▸ step u y hy (ih y (show T.alt.degree y < T.alt.degree x by omega) hy)

theorem step_degree (u : T.Rˣ) {y : T.R} (hy : y ≠ 0) :
    T.alt.degree (u*T.δ*y) = T.alt.degree y + 1 := by
  rw [T.alt.degree_mul (T.alt.mul_ne u.ne_zero T.delta_ne) hy,
    T.alt.degree_left_unit u T.delta_ne,T.delta_degree,add_comm]

/-- `prop:module`(b). One unit followed by exactly χ(x) conjugates
of t−1 by units of R. -/
theorem factorization (h : DifferenceClosed T.σ) (x : T.R) (hx : x ≠ 0) :
    ∃ (u : T.Rˣ) (l : List T.Rˣ), l.length = T.alt.degree x ∧
      x = u * (l.map (fun v : T.Rˣ => (↑v⁻¹ : T.R)*T.δ*v)).prod := by
  refine T.factor_induction h (C := fun z => ∃ (u : T.Rˣ) (l : List T.Rˣ),
    l.length = T.alt.degree z ∧ z = u * (l.map (fun v : T.Rˣ => (↑v⁻¹ : T.R)*T.δ*v)).prod)
    ?_ ?_ x hx
  · intro u
    exact ⟨u,[],by simp [(T.alt.unit_iff u.ne_zero).mp u.isUnit]⟩
  · intro u y hy ih
    obtain ⟨v,l,hl,he⟩ := ih
    refine ⟨u*v,v::l,by rw [List.length_cons,hl,T.step_degree u hy],?_⟩
    rw [he,List.map_cons,List.prod_cons,Units.val_mul]
    simp only [mul_assoc,Units.mul_inv_cancel_left]

end Twins
end
end FreeCenter
