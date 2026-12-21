module

public import FreeCenter.GradedChain
public import FreeCenter.Amalgam.Graded
public import FreeCenter.SkewGrading

/-! The conjugating shift in `lem:conj`, lines 340–344. A one-sided
sequence of amalgams suffices because the skew fraction construction
accepts even a nonsurjective endomorphism. -/

@[expose] public section

namespace FreeCenter

universe u

/-- Two graded embeddings of the same division ring. -/
structure ShiftStep where
  S : Type u
  T : Type u
  [ringS : DivisionRing S]
  [ringT : DivisionRing T]
  G : Grading S
  H : Grading T
  i : S →+* T
  j : S →+* T
  hi : G.Preserves H i
  hj : G.Preserves H j

attribute [instance] ShiftStep.ringS ShiftStep.ringT

namespace ShiftStep

noncomputable section

open Amalgam

/-- Amalgamate two copies so that the second copy of a(x) becomes
the first copy of b(x). The incoming domain can live in any universe. -/
def start {P : Type*} {V : Type u} [DivisionRing P] [DivisionRing V]
    {F : Grading P} {G : Grading V} {a b : P →+* V}
    (ha : F.Preserves G a) (hb : F.Preserves G b) : ShiftStep.{u} where
  S := V
  T := (model b a).D
  G := G
  H := (graded_fractions hb ha).choose
  i := inLeft b a
  j := inRight b a
  hi := (graded_fractions hb ha).choose_spec.1
  hj := (graded_fractions hb ha).choose_spec.2

variable (s : ShiftStep.{u})

def seq : ℕ → ShiftStep.{u}
  | 0 => s
  | n+1 => start (seq n).hi (seq n).hj

def chain : GradedChain.{u} where
  D n := (s.seq n).S
  gr n := (s.seq n).G
  inc n := (s.seq n).i
  graded n := (s.seq n).hi

def other (n : ℕ) : s.chain.D n →+* s.chain.D (n+1) := (s.seq n).j

theorem commute (n) (x) : s.other (n+1) (s.chain.inc n x) = s.chain.inc (n+1) (s.other n x) :=
  (agree (s.seq n).j (s.seq n).i x).symm

def shift := s.chain.shift s.other s.commute

theorem shift_graded : s.chain.grading.Preserves s.chain.grading s.shift :=
  s.chain.shift_graded s.other s.commute (fun n => (s.seq n).hj)

def of : s.S →+* s.chain.Limit := s.chain.of 0

theorem shift_initial {x y : s.S} (h : s.j x = s.i y) : s.shift (s.of x) = s.of y := by
  change s.chain.of 1 (s.j x) = _
  rw [h]
  exact s.chain.of_inc 0 y

/-- Common central coefficients remain fixed and central at every stage. -/
theorem central_limit (x : s.S) (he : s.j x = s.i x) (hc : ∀ a, x * a = a * x)
    (ht : ∀ a, s.i x * a = a * s.i x) (z : s.chain.Limit) : s.of x * z = z * s.of x := by
  have rep (n : ℕ) : ∃ a : s.chain.D n, s.of x = s.chain.of n a ∧
      s.other n a = s.chain.inc n a ∧ (∀ b, a*b = b*a) ∧
      ∀ b, s.chain.inc n a * b = b * s.chain.inc n a := by
    induction n with
    | zero => exact ⟨x, rfl, he, hc, ht⟩
    | succ n ih =>
      obtain ⟨a, ha, he, _, ht⟩ := ih
      have hnext (b) : s.chain.inc (n+1) (s.other n a) * b =
          b * s.chain.inc (n+1) (s.other n a) :=
        central (s.seq n).j (s.seq n).i a
          (show ∀ b, s.other n a * b = b * s.other n a by rw [he]; exact ht) ht b
      rw [he] at hnext
      exact ⟨s.chain.inc n a, ha.trans (s.chain.of_inc n a).symm,
        by rw [s.commute, he], ht, hnext⟩
  induction z using s.chain.induction with
  | h n z =>
    obtain ⟨a, ha, _, hz, _⟩ := rep n
    rw [ha, ← map_mul, hz, map_mul]

end
end ShiftStep

/-- The extension part of `lem:conj`. A graded k-isomorphism is
encoded by two embeddings, allowing the two copies to overlap in V.
All common central elements of the domain are preserved. -/
theorem graded_conjugator {P : Type*} {V : Type u} [DivisionRing P] [DivisionRing V]
    {F : Grading P} {G : Grading V} {a b : P →+* V}
    (ha : F.Preserves G a) (hb : F.Preserves G b) :
    ∃ (W : Type u) (_ : DivisionRing W) (H : Grading W) (i : V →+* W) (u : Wˣ),
      G.Preserves H i ∧ H.Even u ∧ (∀ x, ad u (i (a x)) = i (b x)) ∧
      ∀ x, a x = b x → (∀ v, a x * v = v * a x) → ∀ w, i (a x) * w = w * i (a x) := by
  let s := ShiftStep.start ha hb
  obtain ⟨W, _, H, i, v, hi, hv, he, hc⟩ := Skew.implement s.shift s.chain.grading s.shift_graded
  have h (x) : s.j (a x) = s.i (b x) := (Amalgam.agree b a x).symm
  refine ⟨W, inferInstance, H, i.comp s.of, v, (s.chain.of_graded 0).comp hi, hv, ?_, ?_⟩
  · intro x
    exact (he _).trans (congrArg i (s.shift_initial (h x)))
  · intro x hx hz
    have hu : s.j (a x) = s.i (a x) := (h x).trans (congrArg s.i hx.symm)
    have ht (w) : s.i (a x) * w = w * s.i (a x) := by
      rw [hx]
      exact Amalgam.central b a x (hx ▸ hz) hz w
    exact hc _ (s.central_limit (a x) hu hz ht) (s.shift_initial hu)

end FreeCenter
