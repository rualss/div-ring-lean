module

public import FreeCenter.Fields.Laurent

/-! Identification of R with the Laurent sum and D with Q ⊕ Qs
in `aux:ring`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


attribute [local instance] shiftAction

theorem poly_mem (x : T.Laurent) : T.poly x ∈ T.Q := by
  rw [Q_eq]
  exact Subfield.subset_closure ⟨_,rfl⟩

/-- Q is the actual Ore field of fractions of the skew Laurent
ring with the specified coefficient inclusion and t. -/
theorem Q_fractions :
    ∃ i : T.Laurent →+* T.Q, T.Q.subtype.comp i = T.poly ∧ LeftFractions i := by
  let i := T.poly.codRestrict T.Q T.poly_mem
  have hi : Function.Injective i := fun _ _ he => T.poly_injective (congrArg Subtype.val he)
  have he : T.Q.subtype.comp i = T.poly := rfl
  have hg : Subfield.closure (Set.range i) = ⊤ := by
    apply top_unique
    intro x _
    have hr : (Subfield.closure (Set.range i)).map T.Q.subtype = T.Q := by
      rw [RingHom.map_field_closure,← Set.range_comp,← RingHom.coe_comp,he]
      exact T.Q_eq.symm
    have hh : x.val ∈ (Subfield.closure (Set.range i)).map T.Q.subtype := hr.symm ▸ x.prop
    obtain ⟨a,ha,he⟩ := hh
    exact (Subtype.ext he : a = x) ▸ ha
  let _ := SkewGroup.oreSet (G := Multiplicative ℤ) (A := T.E)
  exact ⟨i,he,Ore.of_generated hi hg⟩

theorem grading_exists :
    ∃ G : Grading T.D, T.GA.Preserves G T.inA.toRingHom ∧ T.GB.Preserves G T.inB.toRingHom := by
  have ha : (Grading.trivial T.E).Preserves T.GA T.f.toRingHom := fun x =>
    (show T.GA.Even (T.f x) from T.GA.mem_even.mp (T.even₀ ▸ range_self T.f x)).trans (map_zero _).symm
  have hb : (Grading.trivial T.E).Preserves T.GB T.g.toRingHom := fun x =>
    (show T.GB.Even (T.g x) from T.GB.mem_even.mp (T.even₁ ▸ range_self T.g x)).trans (map_zero _).symm
  exact Amalgam.graded_fractions ha hb

def G := T.grading_exists.choose

theorem graded₀ : T.GA.Preserves T.G T.inA.toRingHom := T.grading_exists.choose_spec.1
theorem graded₁ : T.GB.Preserves T.G T.inB.toRingHom := T.grading_exists.choose_spec.2

theorem odd_s : T.G.Odd T.sD := T.graded₀.odd T.odd₀
theorem even_t : T.G.Even T.tD := by
  have hs : T.G.Odd (↑(T.tD*T.sD) : T.D) := T.s₁_eq ▸ T.graded₁.odd T.odd₁
  rw [Units.val_mul] at hs
  have ht := hs.mul T.odd_s.inv
  rwa [mul_inv_cancel_right₀ T.sD.ne_zero] at ht

theorem even_E (x) : T.G.Even (T.inE x) :=
  T.graded₀.even (show T.GA.Even (T.f x) from T.GA.mem_even.mp (T.even₀ ▸ range_self T.f x))

theorem even_Q : T.Q ≤ T.G.even := by
  apply Subfield.closure_le.mpr
  rintro _ (rfl | ⟨a,rfl⟩)
  · exact T.even_t
  · exact T.even_E _

theorem square_D : (T.sD : T.D) * T.sD = T.inE T.c := by
  rw [← Units.val_mul, ← pow_two,T.sD_square]
  rfl

theorem unique {a b d e : T.D} (ha : T.G.Even a) (hb : T.G.Even b)
    (hd : T.G.Even d) (he : T.G.Even e)
    (h : a+b*T.sD = d+e*T.sD) : a = d ∧ b = e := by
  have h₁ := T.G.parts_unique ha (hb.mul_odd T.odd_s)
  have h₂ := T.G.parts_unique hd (he.mul_odd T.odd_s)
  rw [h] at h₁
  exact ⟨h₁.1.symm.trans h₂.1,(Units.mul_left_inj _).mp (h₁.2.symm.trans h₂.2)⟩

theorem pair_mul (a b d e : T.D) :
    (a+b*T.sD)*(d+e*T.sD) =
      (a*d+b*ad T.sD e*T.inE T.c) + (a*e+b*ad T.sD d)*T.sD := by
  have he (t : T.D) : ad T.sD t * T.sD = T.sD * t := ((ad_eq_iff _ _ _).mp rfl).symm
  rw [← square_D]
  simp only [add_mul,mul_add,mul_assoc]
  rw [← mul_assoc (ad T.sD e),he,he,mul_assoc (T.sD : T.D)]
  ac_rfl

theorem poly_span (x : T.R) :
    ∃ a ∈ T.poly.range, ∃ b ∈ T.poly.range, a+b*T.sD = T.ofR x := by
  induction x using Amalgam.induction T.f.toRingHom T.g.toRingHom with
  | l x =>
    obtain ⟨⟨a,b⟩,rfl,_⟩ := T.repr₀ x
    refine ⟨_,T.poly_coeff a,_,T.poly_coeff b,?_⟩
    change _ = T.inA (T.f a + T.f b * T.s₀)
    rw [map_add,map_mul,inA_base,inA_base]
    rfl
  | r x =>
    obtain ⟨⟨a,b⟩,rfl,_⟩ := T.repr₁ x
    refine ⟨_,T.poly_coeff a,_,mul_mem (T.poly_coeff b) T.poly_t,?_⟩
    change _ = T.inB (T.g a + T.g b * T.s₁)
    rw [map_add,map_mul,inB_base,inB_base,mul_assoc,← Units.val_mul,← T.s₁_eq,umap_val]
  | mul x y hx hy =>
    obtain ⟨a,ha,b,hb,hx⟩ := hx
    obtain ⟨c,hc,d,hd,hy⟩ := hy
    erw [map_mul,← hx,← hy,T.pair_mul]
    exact ⟨_,add_mem (mul_mem ha hc) (mul_mem (mul_mem hb (T.poly_ad hd)) (T.poly_coeff _)),
      _,add_mem (mul_mem ha hd) (mul_mem hb (T.poly_ad hc)),rfl⟩
  | add x y hx hy =>
    obtain ⟨a,ha,b,hb,hx⟩ := hx
    obtain ⟨c,hc,d,hd,hy⟩ := hy
    exact ⟨_,add_mem ha hc,_,add_mem hb hd,by erw [map_add,← hx,← hy,add_mul,add_add_add_comm]⟩

/-- R = E[t^±1;σ] ⊕ E[t^±1;σ]s inside D. -/
theorem R_decomposition (x : T.R) :
    ∃! p : T.Laurent × T.Laurent, T.poly p.1 + T.poly p.2 * T.sD = T.ofR x := by
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,he⟩ := T.poly_span x
  refine ⟨(a,b),he,fun p hp => ?_⟩
  have h (u) : T.G.Even (T.poly u) := T.even_Q (T.poly_mem _)
  obtain ⟨h₁,h₂⟩ := T.unique (h _) (h _) (h _) (h _) (hp.trans he.symm)
  exact Prod.ext (T.poly_injective h₁) (T.poly_injective h₂)

theorem generated_D : Subfield.closure (insert (T.sD : T.D) (T.Q : Set T.D)) = ⊤ := by
  apply top_unique
  rw [← T.full.generates,Subfield.closure_le]
  rintro _ ⟨x,rfl⟩
  obtain ⟨⟨a,b⟩,he,_⟩ := T.R_decomposition x
  rw [← he]
  exact add_mem (Subfield.subset_closure (Or.inr (T.poly_mem _)))
    (mul_mem (Subfield.subset_closure (Or.inr (T.poly_mem _)))
      (Subfield.subset_closure (Set.mem_insert _ _)))

theorem Q_eq_even : T.Q = T.G.even := by
  have h : StableEven T.G T.sD T.Q :=
    ⟨T.odd_s,T.even_Q,by rw [square_D]; exact T.coeff_mem _,fun _ => T.Q_ad⟩
  exact h.intersection.symm.trans (by rw [generated_D,top_inf_eq])

/-- D = Q ⊕ Qs, with uniqueness even for noncentral E. -/
theorem D_decomposition (x : T.D) :
    ∃! p : T.Q × T.Q, p.1.val + p.2.val * T.sD = x := by
  rw [Q_eq_even]
  exact T.G.odd_decomposition T.odd_s T.sD.ne_zero _

end Twins
end
end FreeCenter
