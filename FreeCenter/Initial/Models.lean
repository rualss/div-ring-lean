module

public import FreeCenter.Results

/-! Any completed system from §§4–6 gives the data needed in
`thm:main`, `thm:gen`, `thm:conj`, `thm:A` and `thm:B`.
No graph choice or transitivity requests are needed. -/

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
    (hv : Representatives G v) {Q : Piece k}
    (j : (point T).Arrow Q) {I : IntervalChain ((start T v hv).extend j)}
    (L : Limits I)

/-- Package the supplied objects, without constructing a new
interval chain or replacing its limit. -/
def from_chain : Model k C :=
  let c : C →ₐ[k] (emptyPiece T).E := originalC k C G α
  ⟨ι,_,I,L,(full_root T v hv j L).choose,L.base.comp c,fun a => L.fixed_base (c a)⟩

theorem from_chain_fields : (from_chain T v hv j L).fields = L.twins := rfl
theorem from_chain_y :
    (from_chain T v hv j L).root.y = umap (L.atZero.comp j).d T.y :=
  (full_root T v hv j L).choose_spec.1

theorem from_chain_embedding (a : C) :
    (from_chain T v hv j L).c a = L.base (originalC k C G α a) := rfl

/-- Direct specialization to the unaugmented singleton Ω. -/
def from_original {I : IntervalChain (start T v hv)} (L : Limits I) : Model k C :=
  from_chain T v hv (Piece.Arrow.id _) L

theorem from_original_fields {I : IntervalChain (start T v hv)} (L : Limits I) :
    (from_original T v hv L).fields = L.twins := rfl

end Initial
end
end FreeCenter
