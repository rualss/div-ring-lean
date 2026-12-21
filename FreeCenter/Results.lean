module

public import FreeCenter.Central.Main

/-! Theorems 1–3 on a single choice of rings. The countability
restriction on C in `thm:main` is essential for the combination with
`thm:gen`, see `aux:abstract`. -/

@[expose] public section

namespace FreeCenter

universe u v w z t

noncomputable section


variable {k : Type v} [Field k] {C : Type z} [DivisionRing C] [Algebra k C]

/-- A system of fields for §§4–6. C embeds in the fixed coefficients.
The extra requests of §9 are expressed separately by `Model.Scheduled`. -/
structure Model (k : Type v) (C : Type z) [Field k] [DivisionRing C] [Algebra k C] where
  ι : Type t
  [nonempty : Nonempty ι]
  S : Start.{u,v,t} k ι
  I : IntervalChain S
  L : Limits I
  root : L.Root
  c : C →ₐ[k] L.E
  fixed : ∀ a, L.σ (c a) = c a

attribute [instance] Model.nonempty

/-- Precisely the additional point-pair and table data required at
lines 1361–1362. The underlying chain itself must be unchanged. -/
def Model.Scheduled (M : Model.{u,v,z,t} k C) : Prop :=
  ∃ J : Intervals M.S, J.toIntervalChain = M.I

namespace Initial

open SkewGroup FreeAction

attribute [local instance] onRows onFirst onLetters onLetters_comm

def originalC (k C G α : Type*) [Field k] [DivisionRing C] [Algebra k C]
    [CommGroup G] [UniqueProds G] [MulAction G α] : C →ₐ[k] CoeffField k C G α :=
  (firstCoeff k C G α).comp (freeCoeff k C (Row α))

/-- The nonidentity words of the original countable alphabet. -/
abbrev OldWords := {x : FreeGroup ℕ // x ≠ 1}

instance : Nonempty OldWords := ⟨⟨_,FreeGroup.of_ne_one 0⟩⟩

theorem build (k : Type v) (C : Type z) [Field k] [DivisionRing C] [Algebra k C] [Countable C] :
    Nonempty (Model.{max v z,v,z,0} k C) := by
  let _ := uniqueProds_of_free Unit
  let T := initialTower k C Unit ℕ
  let v := fun j : OldWords => j.val
  have hv : Representatives Unit v := all_words Unit ℕ
  let B := start T v hv
  have : Countable B.P.E := point_countable T
  obtain ⟨m⟩ := Start.complete.{z,v,0} B (Piece.Ext.base B.P)
  obtain ⟨F,_,_⟩ := full_root T v hv m.j m.L
  let i : C →ₐ[k] B.M.E := originalC k C Unit ℕ
  exact ⟨⟨OldWords,B.extend m.j,m.seq.toIntervalChain,m.L,F,m.L.base.comp i,fun a => m.L.fixed_base (i a)⟩⟩

end Initial

namespace Model

variable (M : Model.{u,v,z,t} k C)

abbrev fields := M.L.twins
abbrev D := M.fields.D
abbrev E := M.fields.E
def inC := M.fields.inE.comp M.c

theorem main : M.fields.Main M.c := M.L.main _
theorem generation : M.L.Generation := M.root.generation

/-- `prop:findim`. Both clauses allow a division k-algebra P in
another universe and any prescribed embedding into D. -/
theorem finite_dimensional {P : Type w} [DivisionRing P] [Algebra k P] [Module.Finite k P]
    (i : P →ₐ[k] M.D) :
    (∃ (u : M.Dˣ) (j : P →ₐ[k] M.E), ∀ p, ad u (i p) = M.fields.inE (j p)) ∧
    ∀ j : P →ₐ[k] C, ∃ u ∈ M.fields.N, ∀ p, ad u (i p) = M.inC (j p) :=
  ⟨M.fields.into_E M.L.rich i,fun j => M.fields.prescribed M.L.rich M.c M.fixed i j⟩

/-- `thm:conj` in the literal subfield formulation. -/
theorem conjugacy (hc : Copies.{v,u,z} k C) (P Q : Subfield M.D)
    [Algebra k P] [Algebra k Q] [Module.Finite k P] [Module.Finite k Q]
    (hp : ∀ x : k, (algebraMap k P x : M.D) = algebraMap k M.D x)
    (hq : ∀ x : k, (algebraMap k Q x : M.D) = algebraMap k M.D x)
    (e : P ≃ₐ[k] Q) : ∃ d ∈ M.fields.N, ∀ x : P, ad d x = e x :=
  M.fields.finite_subfields M.L.rich M.c M.fixed hc P Q hp hq e

end Model

/-- Theorem 1, all four parts with exactly the countability
hypothesis on C. -/
theorem main (k : Type v) (C : Type z) [Field k] [DivisionRing C] [Algebra k C] [Countable C] :
    ∃ (T : Twins.{max v z} k) (c : C →ₐ[k] T.E), T.Main c := by
  obtain ⟨M⟩ := Initial.build k C
  exact ⟨M.fields,M.c,M.main⟩

/-- `thm:main`, `thm:gen`, and `thm:conj` for exactly the same D,
E, pieces, inclusion of C and character χ. -/
theorem first_three (k : Type v) (C : Type z) [Field k] [DivisionRing C] [Algebra k C] [Countable C] :
    ∃ M : Model.{max v z,v,z,0} k C, M.fields.Main M.c ∧ M.L.Generation ∧
      (Copies.{v,max v z,z} k C → ∀ (P Q : Subfield M.D)
        [Algebra k P] [Algebra k Q] [Module.Finite k P] [Module.Finite k Q],
        (∀ x : k, (algebraMap k P x : M.D) = algebraMap k M.D x) →
        (∀ x : k, (algebraMap k Q x : M.D) = algebraMap k M.D x) →
        ∀ e : P ≃ₐ[k] Q, ∃ d ∈ M.fields.N, ∀ x : P, ad d x = e x) := by
  obtain ⟨M⟩ := Initial.build k C
  exact ⟨M,M.main,M.generation,M.conjugacy⟩

end
end FreeCenter
