module

public import FreeCenter.Stable.Unique

/-! Theorem 7, `thm:ring`, on the intervals carrying the
simultaneous transitivity schedule. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Reduction

def SimpleInjectives : Prop :=
  IsSimpleModule T.R T.A ∧ Module.Injective T.R T.A ∧
  ∀ (V : Type w) [AddCommGroup V] [Module T.R V] [IsSimpleModule T.R V],
    Nonempty (T.A ≃ₗ[T.R] V) ∧ Module.Injective T.R V

theorem simple_injectives (h : DifferenceClosed T.σ) : SimpleInjectives.{u,v,w} T := by
  refine ⟨T.simple,T.injective h,?_⟩
  intro V _ _ _
  obtain ⟨e⟩ := T.unique_simple h V
  exact ⟨⟨e⟩,(Module.Baer.of_equiv e (T.baer h)).injective⟩

/-- State part (c) also with matrices in the ambient D. P and Q
are invertible over R itself. -/
def MatrixForm : Prop :=
  ∀ {m n r : ℕ} (A : Mat T.D m n), (∀ i j, A i j ∈ T.ofR.range) →
    0 < r → Reduction.rank A = r → r ≤ m ∧ r ≤ n ∧ columnRank A = r ∧
    ∃! q : ℕ, ∃ (P : (Mat T.R m m)ˣ) (Q : (Mat T.R n n)ˣ),
      P.val.map T.ofR * A * Q.val.map T.ofR = (normal (T.δ^q) r m n).map T.ofR

theorem matrix_form (h : T.Rich) (ht : T.UnitTransitive) : T.MatrixForm := by
  intro m n r A ha hr hd
  choose B hB using fun i j => RingHom.mem_range.mp (ha i j)
  let C := Matrix.of B
  have he : C.map T.ofR = A := Matrix.ext hB
  subst A
  obtain ⟨hm,hn,hc,q,⟨P,Q,hq⟩,hu⟩ := normal_form T h ht C hr hd
  refine ⟨hm,hn,hc,q,⟨P,Q,by rw [← Matrix.map_mul,← Matrix.map_mul,hq]⟩,?_⟩
  rintro p ⟨U,V,hp⟩
  rw [← Matrix.map_mul,← Matrix.map_mul] at hp
  refine hu p ⟨U,V,?_⟩
  exact Matrix.ext fun i j => T.full.injective (congrArg (fun M => M i j) hp)

structure RingResults : Prop where
  simple : IsSimpleRing T.R
  nonartinian : ¬ IsArtinianRing T.R ∧ ¬ IsArtinianRing T.Rᵐᵒᵖ
  domain : NoZeroDivisors T.R
  euclidean : ∀ x : T.R, x ≠ 0 → ∀ y : T.R,
    (∃ q, y-x*q = 0 ∨ T.alt.degree (y-x*q) < T.alt.degree x) ∧
    (∃ q, y-q*x = 0 ∨ T.alt.degree (y-q*x) < T.alt.degree x)
  leftModule : SimpleInjectives.{u,v,w} T
  reversed : Nonempty (T.opposite.R ≃+* T.Rᵐᵒᵖ)
  rightModule : SimpleInjectives.{u,v,w} T.opposite
  bass : LeftStableOne T.R ∧ RightStableOne T.R
  sums : ∀ a : T.R, ∃ p q : T.Rˣ, (p : T.R) + q = a
  form : T.MatrixForm

theorem ring_results (h : T.Rich) (ht : T.UnitTransitive) : RingResults.{u,v,w} T :=
  ⟨T.simple_ring h.diff,T.not_artinian,inferInstance,fun _ => T.euclidean,
    T.simple_injectives h.diff,⟨T.reverse⟩,T.opposite.simple_injectives (T.opposite_closed h.diff),
    T.bass h ht,T.sum_units h ht,T.matrix_form h ht⟩

end Twins

namespace Limits

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : Intervals S}
    {L : Limits I.toIntervalChain} [Nonempty ι]

theorem Root.theorem_seven (F : L.Root) :
    Twins.RingResults.{u,v,z} L.twins ∧
    (∀ j, NonUnitalSubring.closure
      ({(F.ringY : L.twins.R),(Root.ringS L j : L.twins.R)} : Set L.twins.R) = ⊤) ∧
    (∃ z : L.twins.Bˣ, (∃ h : L.twins.Rˣ, MulAut.conj h F.ringY = L.twins.j₁ z) ∧
      Subsemigroup.closure ({F.ringY,L.twins.j₁ z} : Set L.twins.Rˣ) = ⊤) :=
  ⟨L.twins.ring_results L.rich L.unit_transitive,F.ring_generation,F.ring_units⟩

end Limits
end
end FreeCenter
