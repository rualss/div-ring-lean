module

public import FreeCenter.Initial.Models
public import FreeCenter.Joint

/-! Reconstruction for every ordinary §4 completion. These applications
of `thm:A`, `thm:B` and `cor:B1` use the given division ring without
assuming the graph or the extra §9 schedule (`aux:coherence`). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Initial


open SkewGroup FreeAction
open scoped commutatorElement

attribute [local instance] onRows onFirst onLetters onLetters_comm

variable {k C G α : Type*} [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α] (T : Tower (rho k C G α))

variable {ι : Type*} [Nonempty ι] (v : ι → FreeGroup α)
    (hv : Representatives G v)

/-- The fields, generation, conjugacy and reconstruction conclusions
with the point Ω itself, for any limit of the original chain. -/
theorem ordinary {I : IntervalChain (start T v hv)} (L : Limits I) (D : Type w)
    [DivisionRing D] :
    let M := from_original T v hv L
    M.FieldConclusions ∧ M.Reconstruction D ∧ L.Generation :=
  ⟨(from_original T v hv L).field_conclusions,(from_original T v hv L).reconstruction D,
    (from_original T v hv L).generation⟩

/-- Literal form of Theorem A for the original D, with no schedule
parameter and an arbitrary target universe. -/
theorem ordinary_A {I : IntervalChain (start T v hv)} (L : Limits I) {D : Type w}
    [DivisionRing D] (Φ : projectiveCommutator L.twins.D →* ProjectiveUnits D)
    (hi : Function.Injective Φ) (ha : AlmostSubnormal Φ.range) :
    (∃! ψ : Orientation L.twins.D D, ∀ x : L.twins.N,
      Φ (derivedProject L.twins.D x) = project D (Orientation.theta ψ x.val)) ∧
    Φ.range = projectiveCommutator D :=
  (from_original T v hv L).theorem_A Φ hi ha

/-- Likewise for a starting point enlarged by any compatible
graded extension. -/
theorem with_extension {Q : Piece k}
    (j : (point T).Arrow Q) {I : IntervalChain ((start T v hv).extend j)}
    (L : Limits I) (D : Type w) [DivisionRing D] :
    let M := from_chain T v hv j L
    M.FieldConclusions ∧ M.Reconstruction D ∧ L.Generation :=
  ⟨(from_chain T v hv j L).field_conclusions,(from_chain T v hv j L).reconstruction D,
    (from_chain T v hv j L).generation⟩

end Initial
end
end FreeCenter
