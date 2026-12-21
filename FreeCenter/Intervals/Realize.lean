module

public import FreeCenter.Intervals.Extensions

/-! Simultaneous realization of all finite graded systems over a
given countable piece (`aux:schedule`, lines 718–725). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


namespace Piece

variable {k : Type v} [Field k] {P Q R : Piece.{u} k}

namespace Arrow

def Answers (f : P.Arrow Q) (p : Problems P.D) : Prop :=
  ∃ x : Fin p.1 → Q.D, p.2.1.Solved f.d.toRingHom x ∧ Q.G.Matches p.2.2 x

theorem Answers.up {f : P.Arrow Q} {p : Problems P.D} (h : f.Answers p)
    (g : Q.Arrow R) {l : P.Arrow R} (he : ∀ a, g.d (f.d a) = l.d a) : l.Answers p := by
  obtain ⟨x,hx,hg⟩ := h
  have hh : g.d.toRingHom.comp f.d.toRingHom = l.d.toRingHom := RingHom.ext he
  refine ⟨g.d.toRingHom ∘ x,?_,g.graded.matches.mpr hg⟩
  rw [← hh]
  exact (System.solved_comp ..).mpr hx

/-- The extension is required to answer every finite request over
the lower ring whenever it has a solution in a graded extension. -/
def Realizes (f : P.Arrow Q) : Prop :=
  ∀ (p : Problems P.D) (W : Type u) [DivisionRing W] (H : Grading W) (i : P.D →+* W),
    CentralOver k i → P.G.Preserves H i →
    ∀ x : Fin p.1 → W, p.2.1.Solved i x → H.Matches p.2.2 x → f.Answers p

theorem Realizes.up {f : P.Arrow Q} (h : f.Realizes) (g : Q.Arrow R) :
    (g.comp f).Realizes :=
  fun p W _ H i hi hg x hx hp => (h p W H i hi hg x hx hp).up g (fun _ => rfl)

theorem Realizes.of_factor {f : P.Arrow Q} {g : Q.Arrow R}
    (h : f.Realizes) {l : P.Arrow R} (he : ∀ a, g.d (f.d a) = l.d a) : l.Realizes :=
  fun p W _ H i hi hg x hx hp => (h p W H i hi hg x hx hp).up g he

end Arrow

/-- All solutions, with their prescribed parities and inequations,
in a single countable graded extension. -/
theorem realize (P : Piece.{u} k) [Countable P.E] : ∃ T : Ext P, T.i.Realizes := by
  classical
  have : Countable P.D := P.countableD
  have : Nonempty (Problems P.D) :=
    ⟨⟨0,⟨∅,∅,Set.finite_empty,Set.finite_empty⟩,fun _ => none⟩⟩
  have h (p : Problems P.D) :
      ∃ V : Ext P, (∃ U : Ext P, U.i.Answers p) → V.i.Answers p := by
    by_cases hp : ∃ U : Ext P, U.i.Answers p
    · exact ⟨hp.choose,fun _ => hp.choose_spec⟩
    exact ⟨Ext.base P,fun hx => (hp hx).elim⟩
  choose q hq using h
  obtain ⟨T,ht⟩ := Ext.together q
  refine ⟨T,?_⟩
  intro p W _ H i hi hg x hx hp
  obtain ⟨Q,hc,f,j,y,hf,hy,hj⟩ := countable_part i hi hg x
  have ha : f.Answers p := by
    refine ⟨y,?_,(hj.matches).mp (by rwa [hy])⟩
    rw [← p.2.1.solved_comp _ j,hf,hy]
    exact hx
  obtain ⟨g,hg⟩ := ht p
  exact (hq p ⟨⟨Q,f⟩,ha⟩).up g hg

/-- A further, possibly infinite, prescribed countable diagram over
P can be included along with all the finite requests. -/
theorem realize_over (P : Piece.{u} k) [Countable P.E] (R : Ext P) :
    ∃ T : Ext P, T.i.Realizes ∧ R.Fits T := by
  obtain ⟨U,hu⟩ := realize P
  obtain ⟨T,⟨g,hg⟩,hr⟩ := U.joint R
  exact ⟨T,hu.of_factor (g := g) hg,hr⟩

end Piece
end
end FreeCenter
