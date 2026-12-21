module

public import FreeCenter.Units.Tree

/-! Theorem 8, `thm:units`, in the model with the §9 schedule. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Model

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] (M : Model.{u} k C)


/-- Here ringN embeds Rˣ into N, scalarN consists of the scalar
units inside N, and projectiveMeet A is (A ∩ Rˣ)/kˣ. -/
theorem theorem_eight (hs : M.Scheduled) :
    (∀ x : M.N, x ∉ M.scalarN → ∀ z : M.N, ∃ b : M.N, ConjugateLength x 4 b ∧
      (z*b).val ∈ M.fields.inR.range) ∧
    (∀ (A : Subgroup M.N) [A.Normal], ¬A ≤ M.scalarN →
      ∀ z : M.N, ∃ a ∈ A, ∃ r : M.fields.Rˣ, z = a * M.ringN r) ∧
    (∀ {G : Type v} [Group G] (f : M.projectiveN →* G), Function.Surjective f →
      IsMulTorsion G → Subsingleton G) ∧
    ∀ (A : Subgroup M.N) [A.Normal], M.scalarN < A → A ≠ ⊤ →
      Nontrivial (M.projectiveMeet A) ∧ IsFreeGroup (M.projectiveMeet A) :=
  ⟨fun _ => M.four_units hs,M.ring_product hs,fun f => M.no_periodic f,
    fun A _ ha hn => ⟨M.meet_nontrivial hs A ha,M.meet_free A hn⟩⟩

end Model
end
end FreeCenter
