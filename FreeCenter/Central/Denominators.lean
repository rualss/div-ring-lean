module

public import FreeCenter.Central.Center

/-! Simultaneous right denominators and finite-dimensional subfields
of D, `prop:findim`, lines 1084–1086. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

open MulOpposite

theorem finite_span {k V : Type*} [Field k] [DivisionRing V] [Algebra k V] [Module.Finite k V]
    {C : V → Prop} (mem : ∀ i, C (Module.finBasis k V i)) (zero : C 0)
    (add : ∀ a b, C a → C b → C (a+b)) (smul : ∀ (a : k) b, C b → C (a • b)) (x) : C x := by
  have hx : x ∈ Submodule.span k (Set.range (Module.finBasis k V)) :=
    by rw [Module.Basis.span_eq]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact mem i
  | zero => exact zero
  | add y z _ _ hy hz => exact add _ _ hy hz
  | smul a b _ hb => exact smul _ _ hb

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)

theorem right_denominator (S : Set T.D) (hs : S.Finite) :
    ∃ b : T.R, b ≠ 0 ∧ ∀ x ∈ S, x*T.ofR b ∈ T.ofR.range := by
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨1,one_ne_zero,fun x hx => hx.elim⟩
  | @insert a S _ _ ih =>
    obtain ⟨b,hb,hx⟩ := ih
    obtain ⟨c,d,hc,he⟩ := T.right_fractions (a*T.ofR b)
    refine ⟨b*c,mul_ne_zero hb hc,fun x h => ?_⟩
    rw [map_mul,← mul_assoc]
    rcases h with rfl | h
    · exact RingHom.mem_range.mpr ⟨d,he.symm⟩
    · exact mul_mem (hx _ h) (T.ofR.mem_range_self _)

variable {V : Type w} [DivisionRing V] [Algebra k V] (f : V →ₐ[k] T.D)

/-- The right ideal of simultaneous denominators of the embedded
division ring. -/
def denominators : Ideal T.Rᵐᵒᵖ where
  carrier := {a | ∀ v, f v*T.ofR a.unop ∈ T.ofR.range}
  zero_mem' := fun _ => by rw [unop_zero,map_zero,mul_zero]; exact zero_mem _
  add_mem' := fun {a b} ha hb v => by
    rw [unop_add,map_add,mul_add]; exact add_mem (ha _) (hb _)
  smul_mem' := fun a b hb v => by
    rw [smul_eq_mul,unop_mul,map_mul,← mul_assoc]; exact mul_mem (hb _) (T.ofR.mem_range_self _)

theorem scalar_image (a : k) : T.ofR (T.i (algebraMap k T.E a)) = algebraMap k T.D a :=
  T.inE.commutes a

variable [Module.Finite k V]

theorem denominators_ne : ∃ b ∈ T.denominators f, b ≠ 0 := by
  obtain ⟨b,hb,he⟩ := T.right_denominator _ (Set.finite_range (f ∘ Module.finBasis k V))
  refine ⟨op b,?_,(op_ne_zero_iff b).mpr hb⟩
  change ∀ x, f x*T.ofR b ∈ T.ofR.range
  refine finite_span (k := k) (fun i => he _ ⟨i,rfl⟩) ?_ ?_ ?_
  · rw [map_zero,zero_mul]; exact zero_mem _
  · intro x y hx hy
    rw [map_add,add_mul]; exact add_mem hx hy
  · intro a x hx
    rw [Algebra.smul_def,map_mul,f.commutes,mul_assoc,← T.scalar_image]
    exact mul_mem (T.ofR.mem_range_self _) hx

theorem into_R : ∃ (u : T.Dˣ) (j : V →+* T.R), ∀ v, T.ofR (j v) = ad u (f v) := by
  obtain ⟨b,hb⟩ := T.alt.dual.principal_left (T.denominators f)
  have hn : b ≠ 0 := by
    intro he
    obtain ⟨x,hx,hx'⟩ := T.denominators_ne f
    rw [hb,he,Ideal.span_singleton_eq_bot.mpr rfl] at hx
    exact hx' hx
  let d := Units.mk0 _ ((map_ne_zero_iff T.ofR T.full.injective).mpr
    (show b.unop ≠ 0 from fun e => hn (congrArg op e)))
  let m := (adAlg k d⁻¹).comp f
  have hm (v) : ∃ r, T.ofR r = m v := by
    have hh : b ∈ T.denominators f := hb.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨r,hr⟩ := RingHom.mem_range.mp (hh v)
    have hvr : op r ∈ T.denominators f := by
      intro a
      change f a * T.ofR r ∈ T.ofR.range
      rw [hr,← mul_assoc,← map_mul]
      exact hh _
    rw [hb,Ideal.mem_span_singleton'] at hvr
    obtain ⟨c,hc⟩ := hvr
    refine ⟨c.unop,?_⟩
    have e : T.ofR b.unop * T.ofR c.unop = f v * T.ofR b.unop := by
      rw [← map_mul,show b.unop * c.unop = r from congrArg unop hc,hr]
    have h := (ad_eq_iff d _ _).mpr e
    change T.ofR c.unop = ad d⁻¹ (f v)
    rw [← h,← ad_mul,inv_mul_cancel,ad_one]
  choose j hj using hm
  let i : V →+* T.R :=
    { toFun := j
      map_one' := T.full.injective (by rw [hj,map_one,map_one])
      map_zero' := T.full.injective (by rw [hj,map_zero,map_zero])
      map_add' := fun _ _ => T.full.injective (by rw [hj,map_add,map_add,hj,hj])
      map_mul' := fun _ _ => T.full.injective (by rw [hj,map_mul,map_mul,hj,hj]) }
  exact ⟨d⁻¹,i,hj⟩

theorem finite_bound (j : V →+* T.R)
    (hj : ∀ a : k, j (algebraMap k V a) = T.i (algebraMap k T.E a)) :
    ∃ n, ∀ x, j x ∈ T.alt.layer n := by
  choose d hd using fun i => T.alt.finite (j (Module.finBasis k V i))
  obtain ⟨n,hn⟩ := (Set.finite_range d).bddAbove
  refine ⟨n,finite_span (k := k) (fun i => T.alt.mono (hn ⟨i,rfl⟩) (hd _)) ?_ ?_ ?_⟩
  · rw [map_zero]; exact zero_mem _
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro a x hx
    rw [Algebra.smul_def,Algebra.commutes,map_mul,hj]
    exact T.alt.scale hx _

end Twins
end
end FreeCenter
