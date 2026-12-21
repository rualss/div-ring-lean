module

public import FreeCenter.Intervals.Extract
public import FreeCenter.Intervals.Requests
public import Mathlib.ModelTheory.Encoding
public import Mathlib.SetTheory.Cardinal.Subfield

/-! Countability of the generated intervals and of the list of systems
in `aux:schedule`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


variable {A D : Type*} [DivisionRing A] [DivisionRing D]

theorem countable_closure {X : Set D} (h : X.Countable) : Countable (Subfield.closure X) :=
  Cardinal.mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max X).trans
    (max_le (Cardinal.mk_le_aleph0_iff.mpr h.to_subtype) le_rfl))

theorem countable_generated {X : Set D} (h : X.Countable) (ht : Subfield.closure X = ⊤) :
    Countable D := by
  have hc : Countable (Subfield.closure X) := countable_closure h
  exact Function.Surjective.countable (f := (Subfield.closure X).subtype) fun a =>
    ⟨⟨a,ht.symm ▸ Subfield.mem_top a⟩,rfl⟩

instance freeField_countable (k A ι : Type*) [Field k] [DivisionRing A] [Algebra k A]
    [Countable A] [Countable ι] : Countable (FreeField k A ι) :=
  countable_generated ((Set.countable_range (freeCoeff k A ι)).union
    (Set.countable_range (freeVar k A ι))) (freeVar_generates _ _ _)

instance skewGroup_countable (A G : Type*) [DivisionRing A] [CommGroup G]
    [MulSemiringAction G A] [UniqueProds G] [Countable A] [Countable G] :
    Countable (SkewGroup.FieldOf A G) :=
  countable_generated ((Set.countable_range _).union (Set.countable_range _))
    (SkewGroup.generate_of_skew _ (SkewGroup.fractions A G).generate)

namespace Initial

variable {k C G α : Type*} [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
    [UniqueProds G] [MulAction G α]

instance tower_countable {ρ : C ≃ₐ[k] C} (T : Tower ρ) [Countable C] : Countable T.Ω := by
  have : Countable T.L :=
    countable_generated ((Set.countable_range T.i).insert _) T.genJ
  exact countable_generated ((Set.countable_range T.j).insert _) T.genα

attribute [local instance] onRows onFirst FreeAction.onLetters FreeAction.onLetters_comm

theorem point_countable [Countable C] [Countable G] [Countable α] (T : Tower (rho k C G α)) :
    Countable (point T).E := by
  have : Countable T.Ω := inferInstance
  exact (point T).injective.countable

end Initial

namespace Piece

variable {k : Type v} [Field k] {P : Piece.{u} k} {Q : Piece.{w} k}

theorem countableD (P : Piece.{u} k) [Countable P.E] : Countable P.D := by
  apply Function.Surjective.countable (f := fun a : P.E × P.E => P.inc a.1 + P.inc a.2 * P.s)
  intro x
  exact (P.decomposition x).exists

theorem countableE (P : Piece.{u} k) [Countable P.D] : Countable P.E := P.injective.countable

theorem Edge.Generates.countable [Countable P.E] {e : P.Edge Q} (h : e.Generates) :
    Countable Q.E :=
  countable_generated ((Set.countable_range e.left).union (Set.countable_range e.right)) h

end Piece

section Systems

variable {V ι : Type*} [Countable V] [Countable ι]

instance system_countable : Countable (System V ι) := by
  classical
  let f (s : System V ι) := (s.finite_eqs.toFinset, s.finite_neqs.toFinset)
  apply Function.Injective.countable (f := f)
  intro a b he
  have ha := congrArg (fun t => (t.1 : Set (Term V ι × Term V ι))) he
  have hb := congrArg (fun t => (t.2 : Set (Term V ι × Term V ι))) he
  simp only [f, Set.Finite.coe_toFinset] at ha hb
  cases a
  cases b
  congr

/-- Arity, coefficients and optional parity requests. -/
abbrev Problems (V : Type*) := Σ n : ℕ, System V (Fin n) × (Fin n → Option Bool)

theorem problems_countable (V : Type*) [Countable V] : Countable (Problems V) :=
  inferInstance

end Systems
end
end FreeCenter
