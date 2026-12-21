module

public import FreeCenter.UnitGeneration.Commutant
public import FreeCenter.Initial.WordIndependence

/-! The original y, J and α in the integral-center union, along
with all word valuations. Inputs to `aux:YZ`, `lem:word`,
`prop:posgen`, and `prop:Runits`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I)

/-- A single y works for the whole family of representatives. -/
structure Root where
  y : L.B₀.Dˣ
  α : L.Eˣ
  J : L.B₀.D
  odd : L.B₀.G.Odd J
  trans : Transcendental k J
  value : (y : L.B₀.D) = L.B₀.inc α * (1+J)
  square : y^2 = L.B₀.s
  parameters : ∀ j, MulAut.conj y (umap L.B₀.inc (L.beta j)) =
    umap L.B₀.inc (L.parameters j)
  word : ∀ j, Transcendental k (L.r j : L.E)

theorem c_trans : Transcendental k (L.c : L.E) := by
  have ht := (transcendental_map_iff L.base).mpr S.trans
  rw [← umap_val,L.base_c] at ht
  exact ht

theorem Root.trans_y {L : Limits I} (Y : L.Root) : Transcendental k (Y.y : L.B₀.D) := by
  apply transcendental_of_pow (n := 2)
  rw [← Units.val_pow_eq_pow_val,Y.square]
  exact L.twins.trans₀ L.c_trans

end Limits

namespace Initial

open SkewGroup FreeAction

attribute [local instance] onRows onFirst onLetters onLetters_comm

variable {k C G α : Type*} [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α] (T : Tower (rho k C G α))


local instance : Algebra k (point T).E := (point T).algE

theorem full_root (v : ι → FreeGroup α) (hv : Representatives G v)
    {Q : Piece k} (f : (point T).Arrow Q)
    {I : IntervalChain ((start T v hv).extend f)} (L : Limits I) :
    ∃ Y : L.Root, Y.y = umap (L.atZero.comp f).d T.y ∧ Y.J = (L.atZero.comp f).d T.oddUnit := by
  let m := L.atZero.comp f
  let y := umap m.d T.y
  let J := m.d T.oddUnit
  obtain ⟨a,ha⟩ := L.B₀.unit_pull (x := umap m.d T.α) (m.graded.even T.evenα)
  have ht : Transcendental k J := (transcendental_map_iff m.d).mpr
    ((transcendental_map_iff T.j).mpr (IndependentPowers.transcendental (i := T.i) T.independentJ))
  have he : (y : L.B₀.D) = L.B₀.inc a * (1+J) := by
    rw [← umap_val,ha,umap_val]
    change m.d ((T.α : T.Ω) * (1+T.oddUnit)) = _
    rw [map_mul,map_add,map_one]
    rfl
  have hs : y ^ 2 = L.B₀.s := by
    unfold y
    rw [← map_pow]
    exact m.odd
  have hbase (x : CoeffField k C G α) :
      L.B₀.inc (L.base x) = m.d (coeff T x) := by
    change L.B₀.inc (m.e ((baseArrow T).e x)) = _
    rw [← m.inc,baseArrow_even]
  have hr (j) : Transcendental k (L.r j : L.E) :=
    (transcendental_map_iff L.base).mpr (R0_trans T (hv.nontrivial j))
  have hu (j) : MulAut.conj y (umap L.B₀.inc (L.beta j)) =
      umap L.B₀.inc (L.parameters j) := by
    have hβ : umap L.B₀.inc (L.beta j) = umap m.d (beta T (v j)) := by
      change umap L.B₀.inc (umap L.base ((start T v hv).β j)) = _
      rw [← start_beta T v hv]
      exact Units.ext (hbase _)
    rw [hβ]
    change MulAut.conj (umap m.d T.y) _ =
      umap L.B₀.inc (umap m.e (U0 T (v j)))
    rw [← m.unit_inc,U0_eq,← umap_conj]
    rfl
  exact ⟨⟨y,a,J,m.graded.odd T.odd_J,ht,he,hs,hu,hr⟩,rfl,rfl⟩

end Initial
end
end FreeCenter
