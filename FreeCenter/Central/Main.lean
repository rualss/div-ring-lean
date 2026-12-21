module

public import FreeCenter.Central.Conjugacy
public import FreeCenter.UnitGeneration.RUnits

/-! The clauses of `thm:main`, the projective identification in
`aux:projective`, and the simultaneous occurrence of `thm:gen`
and `thm:conj` in the same model. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

variable {k : Type v} [Field k] {C : Type z} [DivisionRing C] [Algebra k C]

/-- Left dimension two for a specified inclusion. A separate copy of
this assertion over the opposite division rings gives right dimension. -/
def DegreeTwo {E A : Type*} [DivisionRing E] [DivisionRing A] (i : E →+* A) : Prop :=
  let _ := Module.compHom A i
  Module.Finite E A ∧ Module.finrank E A = 2

theorem degree_two {E A : Type*} [DivisionRing E] [DivisionRing A] (i : E →+* A) (s : A)
    (h : ∀ x : A, ∃! p : E × E, i p.1 + i p.2*s = x) : DegreeTwo i := by
  let _ := Module.compHom A i
  let f : E × E →ₗ[E] A :=
    { Quadratic.make i s with
      map_smul' := fun a p => by
        change i (a*p.1) + i (a*p.2)*s = i a*(i p.1+i p.2*s)
        rw [map_mul,map_mul,mul_add,mul_assoc] }
  have hf : Function.Bijective f := Quadratic.bijective h
  exact ⟨Module.Finite.of_surjective f hf.surjective,
    (LinearEquiv.ofBijective f hf).finrank_eq.symm.trans (by
      rw [Module.finrank_prod,Module.finrank_self])⟩

/-- Scalar units as an actual subgroup of the ambient group. -/
abbrev Scalars (k V : Type*) [Field k] [DivisionRing V] [Algebra k V] :=
  unitsOf (algebraMap k V).fieldRange

theorem scalar_range (k V : Type*) [Field k] [DivisionRing V] [Algebra k V] :
    Scalars k V = (umap (Algebra.ofId k V)).range :=
  SetLike.ext (fun _ => umap_range_iff (i := Algebra.ofId k V))

/-- Uniform simplicity with the four-conjugate bound, and the class
count in the algebraically closed case. The first field specifies the
denominator in the projective quotient. -/
structure ProjectiveResults (k V : Type*) [Field k] [DivisionRing V] [Algebra k V] : Prop where
  center : Subgroup.center Vˣ = Scalars k V
  uniform : FourSimple (ProjectiveUnits V)
  simple : IsSimpleGroup (ProjectiveUnits V)
  classes : IsAlgClosed k → Nat.card (ConjClasses (ProjectiveUnits V)) = 2

theorem EC.projective_results {V : Type*} [DivisionRing V] [Algebra k V] (h : EC k V) :
    ProjectiveResults k V :=
  ⟨h.unit_center,h.projective_four,h.projective_simple,fun _ => h.projective_classes⟩

namespace Twins

variable (T : Twins.{u} k)

theorem scalar_units (h : T.Rich) : Scalars k T.D ≤ T.N := by
  intro a ha
  have hh : (a : T.D) ∈ T.inE.toRingHom.fieldRange := by
    obtain ⟨c,hc⟩ := RingHom.mem_fieldRange.mp (show (a : T.D) ∈ (algebraMap k T.D).fieldRange from ha)
    exact RingHom.mem_fieldRange.mpr ⟨_,(T.inE.commutes c).trans hc⟩
  obtain ⟨u,rfl⟩ := umap_range_iff.mp hh
  exact T.contains_E h u

/-- The projective quotient has precisely the scalar denominator
inside N, as used in line 219. -/
theorem projective_N (h : T.Rich) (he : ringCenter T.D = (algebraMap k T.D).fieldRange) :
    let K := (Scalars k T.D).subgroupOf T.N
    (Scalars k T.D ≤ T.N) ∧ ∃ _ : K.Normal, Nonempty ((T.N ⧸ K) ≃* projectiveCommutator T.D) := by
  have hz : Subgroup.center T.Dˣ = Scalars k T.D := (unitsOf_ringCenter T.D).symm.trans
    (congrArg unitsOf he)
  refine ⟨T.scalar_units h,?_⟩
  rw [← hz]
  exact ⟨inferInstance,⟨projectiveCommutatorEquiv T.D⟩⟩

/-- All four clauses of `thm:main`. Here B₀=A, B₁=B. E and the
two pieces are embedded by inE, inA, inB, and C by inE ∘ c. -/
structure Main (c : C →ₐ[k] T.E) : Prop where
  central : ringCenter T.D = (algebraMap k T.D).fieldRange
  rank : Module.rank k T.D = Cardinal.aleph0
  surjective : Function.Surjective T.χ
  kernel : T.χ.ker = T.N
  perfect : ⁅T.N,T.N⁆ = T.N
  scalars : Scalars k T.D ≤ T.N
  base : Function.Injective (T.inE.comp c)
  left : T.inA.comp T.f = T.inE
  right : T.inB.comp T.g = T.inE
  dimension₀ : DegreeTwo T.f.toRingHom ∧ DegreeTwo T.f.toRingHom.op
  dimension₁ : DegreeTwo T.g.toRingHom ∧ DegreeTwo T.g.toRingHom.op
  elementary₀ : RingElementary T.f.toRingHom
  elementary₁ : RingElementary T.g.toRingHom
  iso₀ : Nonempty (T.E ≃ₐ[k] T.A)
  iso₁ : Nonempty (T.E ≃ₐ[k] T.B)
  ec : EC k T.E ∧ EC k T.A ∧ EC k T.B
  projective : ProjectiveResults k T.E ∧ ProjectiveResults k T.A ∧ ProjectiveResults k T.B

end Twins

theorem k_iso {E A : Type*} [DivisionRing E] [DivisionRing A] [Algebra k E] [Algebra k A]
    (h : ∃ e : E ≃+* A, ∀ a : k, e (algebraMap k E a) = algebraMap k A a) :
    Nonempty (E ≃ₐ[k] A) := by
  obtain ⟨e,he⟩ := h
  refine ⟨{ e with map_smul' := fun a b => ?_ }⟩
  change e (a • b) = a • e b
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,he]

namespace Limits

variable {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}
  (L : Limits I) [Nonempty ι]

theorem main (c : C →ₐ[k] L.E) : L.twins.Main c := by
  have h := L.rich
  exact ⟨L.center,L.twins.rank,L.twins.surjective,L.twins.kernel h,
    Subgroup.isPerfect_iff.mp (L.twins.perfect_N h),L.twins.scalar_units h,
    (L.twins.inE.comp c).toRingHom.injective,rfl,AlgHom.ext L.twins.inB_base,
    ⟨degree_two _ _ L.twins.repr₀,degree_two _ _ L.twins.opposite.repr₀⟩,
    ⟨degree_two _ _ L.twins.repr₁,degree_two _ _ L.twins.opposite.repr₁⟩,
    L.limit₀.2.2.1,L.limit₁.2.2.1,k_iso L.limit₀.2.2.2,k_iso L.limit₁.2.2.2,
    ⟨h.ecE,h.ecA,h.ecB⟩,⟨h.ecE.projective_results,h.ecA.projective_results,h.ecB.projective_results⟩⟩

end Limits
end
end FreeCenter
