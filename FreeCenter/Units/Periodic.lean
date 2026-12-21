module

public import FreeCenter.Units.Correct
public import FreeCenter.Graph.Normal
public import Mathlib.GroupTheory.Torsion

/-! No nontrivial periodic image of the scalar quotient, and
nontriviality of the intersection modulo scalars. See `thm:units`
parts (a)–(c). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Model

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] (M : Model.{u} k C)


/-- The extra §9 data provide unit transitivity on exactly this
model. Reconstruction does not require this premise. -/
theorem scheduled_transitive (hs : M.Scheduled) : M.fields.UnitTransitive := by
  obtain ⟨J,hJ⟩ := hs
  have ht (I : IntervalChain M.S) (h : J.toIntervalChain = I) (L : Limits I) :
      L.twins.UnitTransitive := by
    subst I
    exact L.unit_transitive
  intro n X Y hx hy
  exact ht _ hJ M.L X Y hx hy

abbrev scalarN : Subgroup M.N := M.fields.scalarN
abbrev ringN := M.fields.inNR M.L.rich
abbrev projectiveN := M.N ⧸ M.scalarN
abbrev meet (A : Subgroup M.N) : Subgroup M.N := A ⊓ M.ringN.range
abbrev projectiveMeet (A : Subgroup M.N) :=
  M.meet A ⧸ M.scalarN.subgroupOf (M.meet A)

theorem scalar_in_ring : M.scalarN ≤ M.ringN.range := by
  intro x hx
  obtain ⟨c,hc⟩ := RingHom.mem_fieldRange.mp
    (show (x.val : M.D) ∈ (algebraMap k M.D).fieldRange from hx)
  have hn : algebraMap k M.E c ≠ 0 := by
    intro he
    exact x.val.ne_zero (hc.symm.trans ((M.fields.inE.commutes c).symm.trans
      (by change M.fields.inE (algebraMap k M.E c) = _; rw [he,map_zero])))
  refine ⟨M.fields.j (Units.mk0 _ hn),Subtype.ext (Units.ext ?_)⟩
  exact (M.fields.inE.commutes c).trans hc

theorem four_units (hs : M.Scheduled) {x : M.N} (hx : x ∉ M.scalarN) (z : M.N) :
    ∃ b : M.N, ConjugateLength x 4 b ∧ (z*b).val ∈ M.fields.inR.range :=
  M.fields.four_units M.L.rich (M.scheduled_transitive hs) M.L.observe hx z

theorem ring_product (hs : M.Scheduled) (A : Subgroup M.N) [A.Normal] (hA : ¬A ≤ M.scalarN) (z : M.N) :
    ∃ a ∈ A, ∃ r : M.fields.Rˣ, z = a * M.ringN r :=
  M.fields.product M.L.rich (M.scheduled_transitive hs) M.L.observe A hA z

theorem periodic_image {G : Type*} [Group G] (f : M.N →* G)
    (hf : Function.Surjective f) (ht : IsMulTorsion G) : Subsingleton G := by
  obtain ⟨n,hn,he⟩ := (ht (f (M.eUnits M.L.c))).exists_pow_eq_one
  have ht' : (↑(M.L.c^n) : M.E) ∉ (algebraMap k M.E).fieldRange := by
    rw [Units.val_pow_eq_pow_val]
    exact transcendental_not_scalar (M.L.c_trans.pow hn)
  have hk : f.ker = ⊤ := M.normal_E _ ht' f.ker inferInstance
    (MonoidHom.mem_ker.mpr (by rw [map_pow,map_pow,he]))
  have h (x : G) : x = 1 := by
    obtain ⟨a,rfl⟩ := hf x
    exact MonoidHom.mem_ker.mp (hk.symm ▸ Subgroup.mem_top a)
  exact ⟨fun a b => (h a).trans (h b).symm⟩

theorem no_periodic {G : Type*} [Group G] (f : M.projectiveN →* G)
    (hf : Function.Surjective f) (ht : IsMulTorsion G) : Subsingleton G :=
  M.periodic_image (f.comp (QuotientGroup.mk' _))
    (hf.comp (QuotientGroup.mk'_surjective M.scalarN)) ht

theorem meet_strict (hs : M.Scheduled) (A : Subgroup M.N) [A.Normal] (ha : M.scalarN < A) :
    M.scalarN < M.meet A := by
  refine lt_of_le_not_ge (le_inf ha.le M.scalar_in_ring) ?_
  intro h
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp ha.not_ge
  obtain ⟨m,hm,hl⟩ := M.fields.short_unit M.L.rich (M.scheduled_transitive hs) M.L.observe hx'
  exact hm (h (show M.ringN m ∈ M.meet A from ⟨hl.mem hx,⟨m,rfl⟩⟩))

theorem meet_nontrivial (hs : M.Scheduled) (A : Subgroup M.N) [A.Normal] (ha : M.scalarN < A) :
    Nontrivial (M.projectiveMeet A) := by
  apply QuotientGroup.nontrivial_iff.mpr
  intro he
  apply (M.meet_strict hs A ha).not_ge
  intro x hx
  exact (show (⟨x,hx⟩ : M.meet A) ∈ M.scalarN.subgroupOf (M.meet A) from
    he.symm ▸ Subgroup.mem_top _)

end Model
end
end FreeCenter
