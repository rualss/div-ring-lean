module

public import FreeCenter.UnitGeneration.Root

/-! The concrete elements of `aux:YZ`, and the positive relation
`lem:word` for all representatives v. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I)


theorem fixed_U (x : S.M.Eˣ) : Commute L.twins.tD (L.twins.inU (umap L.base x)) := by
  apply Units.ext
  exact (L.twins.exchange (L.base x)).trans (by
    change L.twins.inE (L.σ (L.base x)) * _ = _
    rw [L.fixed_base]; rfl)

theorem aD_eq (j) : L.twins.inU (L.a j) =
    L.twins.inU (L.r j) * (MulAut.conj L.twins.sD (L.twins.inU (L.r j)))⁻¹ := by
  rw [L.a_eq,map_mul,map_inv,L.twins.inU_reflect]
  rfl

theorem betaD_eq (j) :
    L.twins.inU (L.beta j) = MulAut.conj (L.twins.inU (L.r j)) (L.twins.sD^2) := by
  rw [L.beta_eq,L.twins.sD_square]
  exact umap_conj L.twins.inE _ _

theorem positive_D (j) :
    L.twins.inU (L.parameters j)^2 * L.twins.sD^2 * (L.twins.inU (L.a j) * L.twins.sD^2) *
      MulAut.conj L.twins.tD (L.twins.inU (L.parameters j)) * MulAut.conj L.twins.sD (L.twins.inU (L.a j)) *
        L.twins.sD^2 = 1 := by
  have he := congrArg L.twins.inU (L.positive j)
  simp only [map_mul,map_pow,map_one] at he
  rw [L.twins.sD_square,L.twins.inU_conj,L.twins.inU_reflect,mul_assoc _ (L.twins.inU _) L.twins.cD]
  exact he

namespace Root

variable {L} (F : L.Root) (j : ι)

def Y : L.twins.Dˣ := L.twins.Aunits F.y
def x (L : Limits I) (j : ι) := L.twins.u * L.twins.inU (L.r j)
def Z := MulAut.conj (x L j) F.Y
def squareZ := F.Z j ^ 2
def π := F.squareZ j * L.twins.sD⁻¹

theorem square_Y : F.Y ^ 2 = L.twins.sD := by
  rw [Y,← map_pow,F.square]
  rfl

theorem inD : MulAut.conj F.Y (L.twins.inU (L.beta j)) = L.twins.inU (L.parameters j) := by
  have he := congrArg (umap L.twins.inA) (F.parameters j)
  rw [umap_conj] at he
  exact he

theorem identities :
    Commute L.twins.u (L.twins.inU (L.r j)) ∧ Commute L.twins.u (L.twins.inU (L.a j)) ∧
    Commute L.twins.u (L.twins.inU (L.beta j)) ∧ Commute L.twins.u L.twins.cD ∧
    F.squareZ j = L.twins.inU (L.a j) * L.twins.tD * L.twins.sD ∧
    F.squareZ j ^ 2 = L.twins.inU (L.beta j) ∧ F.π j = L.twins.inU (L.a j) * L.twins.tD := by
  rw [L.aD_eq,L.betaD_eq,← L.twins.sD_square]
  exact yz_identities L.twins.u_val L.twins.sD_reflect (L.fixed_U (S.r j)) F.square_Y rfl

/-- `lem:word`. No inverses are used in WordRelation or either
positive closure. -/
theorem word_relation :
    WordRelation F.Y (F.Z j) ∧
    Subsemigroup.closure ({F.Y,F.Z j} : Set L.twins.Dˣ) =
      (Subgroup.closure ({F.Y,F.Z j} : Set L.twins.Dˣ)).toSubmonoid.toSubsemigroup ∧
    Subsemigroup.closure ({F.Y,F.squareZ j} : Set L.twins.Dˣ) =
      (Subgroup.closure ({F.Y,F.squareZ j} : Set L.twins.Dˣ)).toSubmonoid.toSubsemigroup := by
  refine yz_word (r := L.twins.inU (L.r j)) L.twins.u_val L.twins.sD_reflect (L.fixed_U (S.r j)) F.square_Y rfl ?_
  dsimp only
  rw [← L.aD_eq,← L.betaD_eq,F.inD]
  exact L.positive_D j

end Root
end Limits
end
end FreeCenter
