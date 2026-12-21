module

public import FreeCenter.Central.Denominators
public import FreeCenter.Alternating.Bound

/-! Move the conjugated finite-dimensional subfield first into a
quadratic piece, then into E, `prop:findim`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

variable {A E : Type*} [DivisionRing A] [DivisionRing E]

theorem MovesInto.finite {i : E →+* A} (h : MovesInto i)
    (X : Set A) (hx : X.Finite) :
    ∃ u : Aˣ, ∀ x ∈ X, ad u x ∈ i.fieldRange := by
  induction X,hx using Set.Finite.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert x S _ hs ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv,a,ha⟩ := h (i ⁻¹' (ad u '' S)) ((hs.image _).preimage i.injective.injOn)
      (ad u x)
    refine ⟨v*u,fun y hy => ?_⟩
    rw [ad_mul]
    rcases hy with rfl | hy
    · exact RingHom.mem_fieldRange.mpr ⟨_,ha.symm⟩
    obtain ⟨b,hb⟩ := RingHom.mem_fieldRange.mp (hu y hy)
    rw [← hb,hv b ⟨y,hy,hb.symm⟩]
    exact i.mem_fieldRange_self _

variable {k : Type v} [Field k] [Algebra k A] [Algebra k E]

theorem GradedEC.move {G : Grading A} (h : GradedEC k G) (i : E →ₐ[k] A)
    (hi : i.toRingHom.fieldRange = G.even) {s : Aˣ} (hs : G.Odd s) :
    MovesInto i.toRingHom := by
  have he (a : E) : G.Even (i a) := G.mem_even.mp (hi ▸ range_self _ _)
  have hc : EvenJoint k G i.toRingHom i.toRingHom :=
    Amalgam.even_joint i.toRingHom i.toRingHom he
      (fun a => ⟨algebraMap k E a,i.commutes a,fun y => by
        change i _ * _ = _ * i _
        rw [i.commutes]; exact Algebra.commutes _ _⟩)
  obtain ⟨_,_,_,f,g,hc,hf,hg,ha⟩ := hc
  exact h.movesInto i.toRingHom hi f g hc hf hg ha hs s.ne_zero

variable {V : Type w} [DivisionRing V] [Algebra k V] [Module.Finite k V]

theorem finite_generates : generated k (Set.range (Module.finBasis k V)) = ⊤ := by
  apply top_unique
  intro x _
  refine finite_span (k := k) (C := fun a => a ∈ generated k (Set.range (Module.finBasis k V)))
    (fun i => subset_generated k (Set.range (Module.finBasis k V)) ⟨i,rfl⟩) (zero_mem _)
    (fun _ _ => add_mem) ?_ x
  intro c y hy
  rw [Algebra.smul_def]
  exact mul_mem (scalar_mem_generated k _ c) hy

theorem finite_move (i : E →ₐ[k] A) (h : MovesInto i.toRingHom) (f : V →ₐ[k] A) :
    ∃ (u : Aˣ) (g : V →ₐ[k] E), ∀ v, ad u (f v) = i (g v) := by
  obtain ⟨u,hu⟩ := h.finite _ (Set.finite_range (f ∘ Module.finBasis k V))
  let p := (adAlg k u).comp f
  have he (v) : p v ∈ i.toRingHom.fieldRange := by
    refine finite_span (k := k) (C := fun v => p v ∈ i.toRingHom.fieldRange)
      (fun j => hu _ ⟨j,rfl⟩) ?_ ?_ ?_ v
    · rw [map_zero]; exact zero_mem _
    · intro a b ha hb; rw [map_add]; exact add_mem ha hb
    · intro a b hb
      rw [Algebra.smul_def,map_mul,p.commutes,← i.commutes]
      exact mul_mem (range_self _ _) hb
  obtain ⟨g,hg⟩ := factor_alg i p he
  exact ⟨u,g,fun v => DFunLike.congr_fun hg.symm v⟩

namespace Twins

variable (T : Twins.{u} k)

theorem bounded_in_R (f : V →ₐ[k] T.D) :
    ∃ (a : T.Dˣ) (j : V →+* T.R) (n : ℕ),
      (∀ v, ad a (f v) = T.ofR (j v)) ∧ ∀ v, j v ∈ T.alt.layer n := by
  obtain ⟨a,j,hj⟩ := T.into_R f
  have hc (c : k) : j (algebraMap k V c) = T.i (algebraMap k T.E c) := by
    apply T.full.injective
    rw [hj,T.scalar_image,f.commutes]
    exact (adAlg k a).commutes c
  obtain ⟨n,hn⟩ := T.finite_bound j hc
  exact ⟨a,j,n,fun v => (hj v).symm,hn⟩

theorem factor_vertex (f : V →ₐ[k] T.D) :
    ∃ u : T.Dˣ, (∀ v, ad u (f v) ∈ T.inA.toRingHom.fieldRange) ∨
      ∀ v, ad u (f v) ∈ T.inB.toRingHom.fieldRange := by
  obtain ⟨a,j,n,hj,hn⟩ := T.bounded_in_R f
  let p := Units.map j.toMonoidHom
  obtain ⟨i,b,hb⟩ := T.alt.bounded p.range n (by rintro _ ⟨x,rfl⟩; exact hn _)
  let u := T.inR b⁻¹ * a
  have he (v : V) : ∃ r ∈ T.alt.P.side i, T.ofR r = ad u (f v) := by
    by_cases hz : v = 0
    · exact ⟨0,zero_mem _,by rw [hz,map_zero,map_zero,map_zero]⟩
    let x := Units.mk0 _ hz
    refine ⟨_,hb (p x) ⟨x,rfl⟩,?_⟩
    rw [show u = _ * a from rfl,ad_mul,hj,ad_apply,MulAut.conj_apply,Units.val_mul,
      Units.val_mul,map_mul,map_mul,map_inv T.inR,inv_inv,inv_inv]
    rfl
  refine ⟨u,?_⟩
  cases i
  · left
    intro v
    obtain ⟨r,hr,he⟩ := he v
    obtain ⟨c,hc⟩ := RingHom.mem_range.mp (show r ∈ T.i₀.range from hr)
    exact RingHom.mem_fieldRange.mpr ⟨c,(congrArg T.ofR hc).trans he⟩
  · right
    intro v
    obtain ⟨r,hr,he⟩ := he v
    obtain ⟨c,hc⟩ := RingHom.mem_range.mp (show r ∈ T.i₁.range from hr)
    exact RingHom.mem_fieldRange.mpr ⟨c,(congrArg T.ofR hc).trans he⟩

theorem into_E (h : T.Rich) (f : V →ₐ[k] T.D) :
    ∃ (u : T.Dˣ) (g : V →ₐ[k] T.E), ∀ v, ad u (f v) = T.inE (g v) := by
  obtain ⟨u,hu | hu⟩ := T.factor_vertex f
  · obtain ⟨g,hg⟩ := factor_alg T.inA ((adAlg k u).comp f) hu
    obtain ⟨v,j,hv⟩ := finite_move T.f (h.grA.move T.f T.even₀ T.odd₀) g
    refine ⟨T.Aunits v*u,j,fun a => ?_⟩
    have e : T.inA (g a) = ad u (f a) := DFunLike.congr_fun hg a
    rw [ad_mul,← e]
    exact (ad_map T.inA v _).symm.trans (congrArg T.inA (hv _))
  · obtain ⟨g,hg⟩ := factor_alg T.inB ((adAlg k u).comp f) hu
    obtain ⟨v,j,hv⟩ := finite_move T.g (h.grB.move T.g T.even₁ T.odd₁) g
    refine ⟨T.Bunits v*u,j,fun a => ?_⟩
    have e : T.inB (g a) = ad u (f a) := DFunLike.congr_fun hg a
    rw [ad_mul,← e]
    exact (ad_map T.inB v _).symm.trans ((congrArg T.inB (hv _)).trans (T.inB_base _))

end Twins
end
end FreeCenter
