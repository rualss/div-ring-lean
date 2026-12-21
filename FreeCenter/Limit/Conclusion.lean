module

public import FreeCenter.Limit.Difference

/-! The three assignments in E and the existence statement tying
`prop:limit` to the input of `con:initial`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I)

def parameters (j : ι) := umap L.atZero.e (S.U j)
def a (j : ι) := umap L.base (S.a j)
def r (j : ι) := umap L.base (S.r j)
def beta (j : ι) := umap L.base (S.β j)

theorem a_eq (j : ι) : L.a j = L.r j * (L.B₀.reflect (L.r j))⁻¹ := by
  have he (x) : umap L.base (S.M.reflect x) = L.B₀.reflect (umap L.base x) :=
    (L.atZero.comp S.F).reflect x
  rw [a,Start.a,map_mul,map_inv,he]
  rfl

theorem beta_eq (j : ι) : L.beta j = MulAut.conj (L.r j) L.c := by
  rw [beta, Start.β, umap_conj, L.base_c]
  rfl

theorem map_pt (j : ℕ) {n : ℕ} (hj : j ≤ n) (x : S.P.Eˣ) :
    umap (L.place n) (umap ((I.W n).pt j) x) = umap (L.pt j) x :=
  Units.ext (L.place_pt n j hj _)

theorem map_base (j : ℕ) {n : ℕ} (hj : j ≤ n) (x : S.M.Eˣ) :
    umap (L.place n) (umap (((I.W n).pt j).comp S.F.e) x) = umap L.base x :=
  Units.ext ((L.place_pt n j hj _).trans (L.pt_base _ _))

theorem positive (j : ι) :
    L.parameters j ^ 2 * L.c * (L.a j * L.c) * umap L.σ.toAlgHom (L.parameters j) *
      (L.B₀.reflect (L.a j) * L.c) = 1 := by
  have he := congrArg (umap (L.place 1)) (I.positive j)
  rw [map_mul,map_mul,map_mul,map_mul,map_pow,L.map_pt 0 (by decide),L.place_c,
    L.map_base 0 (by decide),L.map_pt 1 le_rfl,L.map_base 0 (by decide),map_one,
    Nat.cast_zero,Nat.cast_one,show L.pt 0 = L.atZero.e from AlgHom.ext L.pt_zero,
    show L.pt 1 = L.σ.toAlgHom.comp L.atZero.e from by rw [pt,zpow_one],
    map_mul (umap L.base),map_mul (umap L.base),L.base_c,
    show umap L.base (S.M.reflect (S.a j)) = L.B₀.reflect (umap L.base (S.a j)) from
      (L.atZero.comp S.F).reflect _] at he
  exact he

theorem place_reflect (n : ℕ) (u : (I.D n).Eˣ) :
    umap (L.place n) ((I.D n).reflect u) =
      umap (L.σ ^ n).toAlgHom (L.B₀.reflect (umap (L.place n) u)) := by
  apply Units.ext
  rw [umap_val,Piece.reflect_val,L.place_theta,zpow_natCast]
  rfl

theorem extraction (j : ι) :
    umap (L.σ ^ 2).toAlgHom (L.B₀.reflect (umap L.atZero.e (S.extra true j))) =
      L.a j ^ (-2 : ℤ) * umap L.atZero.e (S.extra false j) * L.a j ^ 3 := by
  have he := congrArg (umap (L.place 2)) (I.extract j)
  rw [L.place_reflect,map_mul,map_mul,map_zpow,map_pow,L.map_base 1 (by decide),
    L.map_pt 0 (by decide),L.map_pt 0 (by decide),Nat.cast_zero,
    show L.pt 0 = L.atZero.e from AlgHom.ext L.pt_zero] at he
  exact he

/-- Both quadratic pieces expressed over the same even field. -/
def second : Piece.{u} k where
  E := L.E
  D := L.B₁.D
  inc := L.inc₁
  G := L.B₁.G
  even := L.range₁
  s := L.B₁.s
  odd := L.B₁.odd

theorem second_c : L.second.c = L.c := umap_injective L.inc₁
  (L.second.inc_c.trans L.square₁.symm)

theorem second_theta (x : L.E) : L.second.θ x = L.σ (L.τ x) :=
  L.second.injective ((L.second.inc_theta x).trans (L.action₁ x))

end Limits

/-- A completion includes the original point, the countable extra
diagram R, and the same sequence of intervals in both limits. -/
structure Completion (S : Start.{u,v,w} k ι) (R : Piece.Ext S.P) where
  Q : Piece.{u} k
  j : S.P.Arrow Q
  seq : Intervals (S.extend j)
  L : Limits seq.toIntervalChain
  diagram : R.Q.Arrow L.B₀
  commutes : ∀ x, diagram.d (R.i.d x) = L.atZero.d (j.d x)

theorem Start.complete (S : Start.{max u v w,v,w} k ι) [Nonempty ι] [Countable S.P.E]
    (R : Piece.Ext S.P) : Nonempty (Completion S R) := by
  obtain ⟨Q,j,I,g,hg⟩ := Start.scheduled.{u,v,w} S R
  obtain ⟨L⟩ := Limits.exists_limits I.toIntervalChain
  refine ⟨⟨Q,j,I,L,(L.even.atLevel 1).comp g,fun x => ?_⟩⟩
  exact (congrArg (L.even.atLevel 1).d (hg x)).trans (L.even.agree 0 _)

namespace Initial

open SkewGroup FreeAction

attribute [local instance] onRows onFirst onLetters onLetters_comm

/-- Existence in the precise application of `prop:limit`, with any
chosen representative v available for the group-word requirement. -/
theorem realization (k : Type v) (C : Type u) (G : Type z) {α : Type w} [Field k]
    [DivisionRing C] [Algebra k C] [CommGroup G] [Module.Free ℤ (Additive G)] [MulAction G α]
    [Countable C] [Countable G] [Countable α] (V : Set (FreeGroup α)) [Nonempty V]
    (hv : Representatives G (fun j : V => j.val)) :
    let _ := uniqueProds_of_free G
    let T := initialTower k C G α
    let S := start T (fun j : V => j.val) hv
    ∀ R : Piece.Ext S.P, Nonempty (Completion S R) := by
  let _ := uniqueProds_of_free G
  let T := initialTower k C G α
  let S := start T (fun j : V => j.val) hv
  have : Countable S.P.E := point_countable T
  exact Start.complete.{max u z,v,w} S

end Initial
end
end FreeCenter
