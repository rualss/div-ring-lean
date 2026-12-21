module

public import FreeCenter.UnitGeneration.Positive

/-! Internal conjugacy in `prop:posgen` and both statements of
`thm:gen`, with exactly the same group, character and coefficient
field as the limit construction. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I)


namespace Root

variable {L} (F : L.Root) (j : ι)

theorem conjugate_to (z : L.Eˣ) (hz : Transcendental k (z : L.E)) [Nonempty ι] :
    ∃ a : L.twins.Aˣ, MulAut.conj (L.twins.Aunits a) F.Y = L.twins.inU z := by
  obtain ⟨a,ha⟩ := L.rich.ecA.transcendental_conjugate F.trans_y
    ((transcendental_map_iff L.twins.f).mpr hz)
  have he : MulAut.conj a F.y = umap L.twins.f z := Units.ext ha
  exact ⟨a,(umap_conj L.twins.inA a F.y).symm.trans (congrArg L.twins.Aunits he)⟩

theorem internal : ∃ n ∈ L.twins.N, MulAut.conj n F.Y = F.Z j := by
  let _ : Nonempty ι := ⟨j⟩
  obtain ⟨a,ha⟩ := F.conjugate_to (L.r j) (F.word j)
  let d := x L j
  let b := L.twins.Aunits a
  have hb : b ∈ L.twins.N := L.twins.contains_A L.rich a
  have hc : MulAut.conj d (L.twins.inU (L.r j)) = L.twins.inU (L.r j) := by
    have hu := (F.identities j).1
    exact (hu.mul_left (Commute.refl _)).mul_inv_cancel
  refine ⟨(MulAut.conj d b)⁻¹*b,mul_mem (inv_mem (Subgroup.Normal.conj_mem _ hb d)) hb,?_⟩
  have hh : MulAut.conj (MulAut.conj d b) (F.Z j) = L.twins.inU (L.r j) := by
    change MulAut.conj (MulAut.conj d b) (MulAut.conj d F.Y) = _
    rw [MulAut.conj_apply (MulAut.conj d b),← map_inv,← map_mul,← map_mul]
    exact (congrArg (MulAut.conj d) ha).trans hc
  rw [map_mul,MulAut.mul_apply,show MulAut.conj b F.Y = _ from ha,← hh,← MulAut.mul_apply,
    ← map_mul,inv_mul_cancel,map_one,MulAut.one_apply]

/-- All three clauses of `prop:posgen`. -/
theorem posgen :
    Subsemigroup.closure ({F.Y,F.Z j} : Set L.twins.Dˣ) = L.twins.N.toSubmonoid.toSubsemigroup ∧
    (∃ n ∈ L.twins.N, MulAut.conj n F.Y = F.Z j) ∧
    NonUnitalSubring.closure ({(F.ringY : L.twins.R),(ringS L j : L.twins.R)} : Set L.twins.R) = ⊤ ∧
    L.twins.inR F.ringY = F.Y ∧ L.twins.inR (ringS L j) = F.Z j ^ 2 :=
  ⟨F.positive j,F.internal j,F.ring_generation j,F.ringY_eq,F.ringS_eq j⟩

theorem degree_x : degree L.twins.χ (x L j) = 1 := by
  let _ : Nonempty ι := ⟨j⟩
  rw [x,degree_mul,L.twins.degree_u L.rich.diff,← L.twins.inU_R,L.twins.degree_unit,add_zero]

end Root

/-- All assertions of Theorem 2 in a single predicate. The two
integer parameters are independent of the prescribed product. -/
def Generation : Prop :=
  (∀ z : L.E, Transcendental k z →
    ∃ a b : L.twins.Dˣ, Subsemigroup.closure ({a,b} : Set L.twins.Dˣ) = ⊤ ∧
      (↑(a*b) : L.twins.D) = L.twins.inE z ∧
      Subsemigroup.closure ({a*b,b*a} : Set L.twins.Dˣ) = L.twins.N.toSubmonoid.toSubsemigroup ∧
      (∃ n ∈ L.twins.N, MulAut.conj n (a*b) = b*a) ∧
      NonUnitalSubring.closure ({↑(a*b),↑(b*a)} : Set L.twins.D) = ⊤ ∧ WordRelation (a*b) (b*a)) ∧
    ∀ m n : ℤ, RealizesDegrees L.twins.χ m n ↔
      m.natAbs.Coprime n.natAbs ∧ (m < 0 ∧ 0 < n ∨ n < 0 ∧ 0 < m)

theorem Root.generation {L : Limits I} (F : L.Root) [Nonempty ι] : L.Generation := by
  let j := Classical.arbitrary ι
  have hg (z : L.Eˣ) (hz : Transcendental k (z : L.E)) :=
    generation_of_posgen L.twins.χ L.twins.surjective (L.twins.kernel L.rich) (Root.degree_x (L := L) j)
      (Y := F.Y) (Z := F.Z j) rfl (F.word_relation j).1 (F.positive j) (F.internal j)
      (L.twins.ring_N L.rich) (z := L.twins.inU z)
      (by obtain ⟨a,ha⟩ := F.conjugate_to z hz; exact ⟨_,ha⟩)
  refine ⟨?_,(hg L.c L.c_trans).2⟩
  intro z hz
  have hn : z ≠ 0 := fun h => transcendental_not_scalar hz (h ▸ zero_mem _)
  obtain ⟨a,b,ha,hb,hc⟩ := (hg (Units.mk0 z hn) hz).1
  exact ⟨a,b,ha,congrArg Units.val hb,hc⟩

end Limits

namespace Initial

open SkewGroup FreeAction

attribute [local instance] onRows onFirst onLetters onLetters_comm

variable {k C G α : Type*} [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α] (T : Tower (rho k C G α))


/-- Theorem 2 on every completion with the original input data.
The extension at the point may be the identity or the §9 enlargement. -/
theorem generation [Nonempty ι] (v : ι → FreeGroup α) (hv : Representatives G v)
    {Q : Piece k} (f : (point T).Arrow Q)
    {I : IntervalChain ((start T v hv).extend f)} (L : Limits I) : L.Generation := by
  obtain ⟨Y,_,_⟩ := full_root T v hv f L
  exact Y.generation

end Initial
end
end FreeCenter
