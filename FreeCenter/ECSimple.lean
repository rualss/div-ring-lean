module

public import FreeCenter.ECFour
public import FreeCenter.AlmostSubnormal
public import Mathlib.GroupTheory.IsPerfect

/-! Uniform simplicity and conjugacy classes in `cor:ec-simple`.
We also record consequences of `lem:ec`(a) needed in §§5 and 10. -/

@[expose] public section

namespace FreeCenter

/-- An explicit uniform bound of four with fixed signs. -/
def FourSimple (G : Type*) [Group G] : Prop :=
  Nontrivial G ∧ ∀ g : G, g ≠ 1 → ∀ b : G,
    ∃ p q r s : G, b = MulAut.conj p g * MulAut.conj q g⁻¹ *
      (MulAut.conj r g * MulAut.conj s g⁻¹)

theorem FourSimple.simple {G : Type*} [Group G] (h : FourSimple G) : IsSimpleGroup G := by
  have := h.1
  constructor
  intro N hn
  by_cases he : N = ⊥
  · exact Or.inl he
  obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp he
  have hg' : (g : G) ≠ 1 := fun e => hg (Subtype.ext e)
  right
  apply top_unique
  intro b _
  obtain ⟨p, q, r, s, rfl⟩ := h.2 _ hg' b
  exact N.mul_mem (N.mul_mem (hn.conj_mem _ g.prop p) (hn.conj_mem _ (N.inv_mem g.prop) q))
    (N.mul_mem (hn.conj_mem _ g.prop r) (hn.conj_mem _ (N.inv_mem g.prop) s))

theorem two_classes {G : Type*} [Group G] [Nontrivial G]
    (h : ∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b) : Nat.card (ConjClasses G) = 2 := by
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  rw [Nat.card_eq_two_iff' (ConjClasses.mk (1 : G))]
  refine ⟨ConjClasses.mk a, ?_, ?_⟩
  · exact fun he => ha (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he))
  · intro c hc
    obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective c
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (h b a (fun e => hc (congrArg _ e)) ha)

variable {V k : Type*} [DivisionRing V] [Field k] [Algebra k V]

theorem EC.project_eq_one (h : EC k V) (x : Vˣ) :
    project V x = 1 ↔ (x : V) ∈ (algebraMap k V).fieldRange := by
  rw [← MonoidHom.mem_ker, mem_ker_project_iff, ← h.center, ← ringCenter_toSubring]
  rfl

theorem EC.projective_nontrivial (h : EC k V) : Nontrivial (ProjectiveUnits V) := by
  obtain ⟨x, y, he⟩ := h.noncommuting
  have hx : x ≠ 0 := by intro e; exact he (by simp [e])
  refine ⟨project V (Units.mk0 x hx), 1, fun h₁ => ?_⟩
  have hz : x ∈ ringCenter V := h.center.symm ▸ (h.project_eq_one _).mp h₁
  exact he (mem_ringCenter.mp hz y).symm

/-- Uniform simplicity with an explicit length bound (`cor:ec-simple`). -/
theorem EC.projective_four (h : EC k V) : FourSimple (ProjectiveUnits V) := by
  refine ⟨h.projective_nontrivial, ?_⟩
  intro g hg b
  have surj : Function.Surjective (project V) := QuotientGroup.mk'_surjective _
  obtain ⟨a, rfl⟩ := surj g
  obtain ⟨c, rfl⟩ := surj b
  obtain ⟨p, q, r, s, he⟩ := h.four_units (mt (h.project_eq_one a).mpr hg) c
  refine ⟨project V p, project V q, project V r, project V s, ?_⟩
  simp only [he, MulAut.conj_apply, map_mul, map_inv]

theorem EC.projective_simple (h : EC k V) : IsSimpleGroup (ProjectiveUnits V) :=
  h.projective_four.simple

/-- The projective quotient has exactly two classes. EC supplies a
noncentral unit for the second class. -/
theorem EC.projective_classes [IsAlgClosed k] (h : EC k V) :
    Nat.card (ConjClasses (ProjectiveUnits V)) = 2 := by
  have := h.projective_nontrivial
  apply two_classes
  intro a b ha hb
  have surj : Function.Surjective (project V) := QuotientGroup.mk'_surjective _
  obtain ⟨u, rfl⟩ := surj a
  obtain ⟨v, rfl⟩ := surj b
  obtain ⟨p, he⟩ := h.nonscalar_conjugate (mt (h.project_eq_one u).mpr ha)
    (mt (h.project_eq_one v).mpr hb)
  have he' : p * u * p⁻¹ = v := Units.ext he
  exact isConj_iff.mpr ⟨project V p, by rw [← map_inv, ← map_mul, ← map_mul, he']⟩

/-- `lem:ec`(a) at x = 1. -/
theorem EC.perfect (h : EC k V) : Group.IsPerfect Vˣ := by
  constructor
  apply top_unique
  intro b _
  obtain ⟨p, q, _, _, he⟩ := h.centralizer_commutator 1 b
    (mem_centralizer.mpr (by rintro _ rfl; rw [one_mul, mul_one]))
  rw [← he, ← commutatorElement_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The input to `lem:subnormal` on each EC piece. -/
theorem EC.divisible_generators (h : EC k V) : GeneratedByDivisibleElements Vˣ := by
  apply top_unique
  intro b _
  exact Subgroup.subset_closure (fun _ hn => h.unit_root b hn)

end FreeCenter
