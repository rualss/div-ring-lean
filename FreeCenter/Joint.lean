module

public import FreeCenter.Intermediate.Result
public import FreeCenter.Graph.Continuum
public import FreeCenter.Graph.Result
public import FreeCenter.Density.Result
public import FreeCenter.Stable.Result
public import FreeCenter.Units.Result
public import FreeCenter.Quotients.Result

/-! Common witnesses for `aux:coherence`. The same interval system
and limit, with one choice of C, one root, one order, one fraction
division ring and one degree character, give all model-dependent
statements. Theorem C is independent of these data. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} {C : Type w} [Field k] [DivisionRing C] [Algebra k C]

namespace Model

variable (M : Model.{u,v,w} k C)

/-- Theorems 1–4, including the conditional hypothesis of Theorem 3. -/
structure FieldConclusions : Prop where
  main : M.fields.Main M.c
  countable : Countable M.D
  transcendental : Transcendental k (M.L.c : M.E)
  generation : M.L.Generation
  conjugacy : Copies.{v,u,w} k C → ∀ (P Q : Subfield M.D)
      [Algebra k P] [Algebra k Q] [Module.Finite k P] [Module.Finite k Q],
      (∀ a : k, (algebraMap k P a : M.D) = algebraMap k M.D a) →
      (∀ a : k, (algebraMap k Q a : M.D) = algebraMap k M.D a) →
      ∀ e : P ≃ₐ[k] Q, ∃ d ∈ M.fields.N, ∀ x : P, ad d x = e x
  intermediate : ∃ e : Subgroup Dih ≃o M.fields.Intermediate,
    (∀ H, (e H).val = M.fields.crossed.field H) ∧
    ∀ P g, g ∈ e.symm P ↔ (M.fields.v g : M.D) ∈ P.val
  finite : ∀ P : M.fields.Intermediate, (P.val ≠ M.fields.Esub ∧ M.fields.finiteOver P) ↔
    ∃ j, P.val = M.fields.extension 0 j
  maximal : ∀ P : M.fields.Intermediate, IsCoatom P ↔ P.val = M.fields.Q ∨ ∃ p : ℕ, p.Prime ∧
    ∃ j : ℤ, 0 ≤ j ∧ j < p ∧ P.val = M.fields.extension p j
  signs : Nonempty (M.fields.fixing ≃* (Signs k × Signs k))
  two : CharP k 2 → Subsingleton M.fields.fixing

theorem field_conclusions : M.FieldConclusions := by
  obtain ⟨ho,hf,hm,hs,ht⟩ := M.L.fields
  exact ⟨M.main,Graph.model_countable M,M.L.c_trans,M.generation,M.conjugacy,ho,hf,hm,hs,ht⟩

/-- The density lemma, Theorems 6–8 and the transitivity proposition.
The module and quotient universes are arbitrary. -/
structure OrderConclusions : Prop where
  density : DenseRange M.fields.matrixUnits ∧ Continuous M.fields.indexChar ∧
    (∀ x, degree M.fields.indexChar (M.fields.matrixUnits x) = -degree M.fields.χ x) ∧
    M.fields.matrixN.range.topologicalClosure = M.fields.H ∧
    Subgroup.closure M.fields.elementary = M.fields.H ∧ Group.IsPerfect M.fields.H
  fractions : ∀ (K : Subgroup M.N) [K.Normal] {g : M.N}, g ∈ K →
    g.val ∉ Scalars k M.D → (K.map M.fields.matrixN).topologicalClosure = M.fields.H ∧
    Fractions K g = (Set.univ : Set M.D)
  transitive : M.fields.UnitTransitive
  ring : Twins.RingResults.{u,v,z} M.fields
  generated : ∀ j, NonUnitalSubring.closure
    ({(M.root.ringY : M.fields.R),(Limits.Root.ringS M.L j : M.fields.R)} : Set M.fields.R) = ⊤
  units : ∃ t : M.fields.Bˣ, (∃ h : M.fields.Rˣ, MulAut.conj h M.root.ringY = M.fields.j₁ t) ∧
    Subsemigroup.closure ({M.root.ringY,M.fields.j₁ t} : Set M.fields.Rˣ) = ⊤
  short : ∀ x : M.N, x ∉ M.scalarN → ∀ z : M.N, ∃ b : M.N, ConjugateLength x 4 b ∧
    (z*b).val ∈ M.fields.inR.range
  decomposition : ∀ (K : Subgroup M.N) [K.Normal], ¬K ≤ M.scalarN →
    ∀ z : M.N, ∃ a ∈ K, ∃ r : M.fields.Rˣ, z = a * M.ringN r
  periodic : ∀ {G : Type z} [Group G] (f : M.projectiveN →* G), Function.Surjective f →
    IsMulTorsion G → Subsingleton G
  free : ∀ (K : Subgroup M.N) [K.Normal], M.scalarN < K → K ≠ ⊤ →
    Nontrivial (M.projectiveMeet K) ∧ IsFreeGroup (M.projectiveMeet K)

theorem order_conclusions (h : M.Scheduled) : OrderConclusions.{u,v,w,z} M := by
  have ht : M.fields.UnitTransitive := M.scheduled_transitive h
  obtain ⟨hs,hd,hp,hf⟩ := M.theorem_eight.{_,z} h
  exact ⟨M.fields.density M.L.rich,M.L.theorem_six,ht,M.fields.ring_results M.L.rich ht,
    M.root.ring_generation,M.root.ring_units,hs,hd,hp,hf⟩

/-- Theorems A and B, (A1), Corollary B1 and the final remark.
There is no countability condition on the target. -/
structure Reconstruction (L : Type z) [DivisionRing L] : Prop where
  embeddings : ∀ Φ : projectiveCommutator M.D →* ProjectiveUnits L,
    Function.Injective Φ → AlmostSubnormal Φ.range →
    (∃! ψ : Orientation M.D L, ∀ x : M.N,
      Φ (derivedProject M.D x) = project L (Orientation.theta ψ x.val)) ∧
    Φ.range = projectiveCommutator L
  determines : Nonempty (projectiveCommutator M.D ≃* projectiveCommutator L) ↔
    Nonempty (L ≃+* M.D) ∨ Nonempty (L ≃+* M.Dᵐᵒᵖ)
  quotients : ∀ (m : ℕ) (Z : Subgroup M.Dˣ) (J W : Subgroup Lˣ),
    ∀ hz : Z ≤ Scalars k M.D, AlmostSubnormal J → ∀ hw : W ≤ Subgroup.center Lˣ ⊓ J,
    let _ := Subgroup.normal_of_le_center (hz.trans M.unit_center.ge)
    let _ := Subgroup.normal_of_le_center (hw.trans inf_le_left)
    ∀ Ψ : Factors.Quot (M.Hm m) Z → Factors.Quot J W,
      ((∃ e : Factors.Quot (M.Hm m) Z ≃* Factors.Quot J W, ⇑e = Ψ) ↔
        ∃ p, M.Describes m Ψ p) ∧
      ∀ p q, M.Describes m Ψ p → M.Describes m Ψ q → p = q
  corollary : M.Consequences L
  binary : Nat.card k = 2 →
    Scalars k M.D = ⊥ ∧ Function.Bijective (derivedProject M.D) ∧
    (Nonempty (M.N ≃* projectiveCommutator L) ↔
      Nonempty (L ≃+* M.D) ∨ Nonempty (L ≃+* M.Dᵐᵒᵖ)) ∧
    IsEmpty (M.N ≃* Lˣ) ∧
    ∀ (H J : Subgroup M.Dˣ) [H.FiniteIndex] [J.FiniteIndex] (e : H ≃* J),
      ∃! f : MulAut M.Dˣ, ∀ x : H, f x.val = (e x).val

theorem reconstruction (L : Type z) [DivisionRing L] : M.Reconstruction L :=
  ⟨M.theorem_A,M.A1 L,fun m => M.theorem_B m (L := L),M.corollary_B1 L,fun h => M.binary_center h L⟩

end Model
end
end FreeCenter
