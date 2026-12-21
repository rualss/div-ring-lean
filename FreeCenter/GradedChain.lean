module

public import FreeCenter.GradedEC
public import Mathlib.Algebra.Colimit.DirectLimit

/-! Direct limits of sequences of graded division rings, for the shift
construction in `lem:conj` and the increasing unions in `prop:limit`. -/

@[expose] public section

namespace FreeCenter

universe u

/-- All the embeddings in the chain preserve the grading. -/
structure GradedChain where
  D : ℕ → Type u
  [ring : ∀ n, DivisionRing (D n)]
  gr : ∀ n, Grading (D n)
  inc : ∀ n, D n →+* D (n+1)
  graded : ∀ n, (gr n).Preserves (gr (n+1)) (inc n)

attribute [instance] GradedChain.ring

namespace GradedChain

noncomputable section

variable (C : GradedChain.{u})

def connect (i j : ℕ) (h : i ≤ j) : C.D i →+* C.D j :=
  Nat.leRecOn (motive := fun n => C.D i →+* C.D n) h
    (fun {n} f => (C.inc n).comp f) (RingHom.id _)

theorem connect_self (n : ℕ) : C.connect n n le_rfl = RingHom.id _ := Nat.leRecOn_self _

theorem connect_succ {i j : ℕ} (h : i ≤ j) :
    C.connect i (j+1) (Nat.le_succ_of_le h) = (C.inc j).comp (C.connect i j h) :=
  Nat.leRecOn_succ h _

instance system : DirectedSystem C.D (fun i j h => C.connect i j h) where
  map_self i x := by rw [C.connect_self]; rfl
  map_map k j i hij hjk x := by
    induction k, hjk using Nat.le_induction with
    | base => rw [C.connect_self]; rfl
    | succ k h ih =>
      rw [C.connect_succ h, C.connect_succ (hij.trans h), RingHom.comp_apply, ih, RingHom.comp_apply]

/-- The canonical division ring of the sequence. -/
abbrev Limit := DirectLimit C.D C.connect

def of (i : ℕ) : C.D i →+* C.Limit := DirectLimit.Ring.of C.D C.connect i

theorem of_connect {i j : ℕ} (h : i ≤ j) (x : C.D i) :
    C.of j (C.connect i j h x) = C.of i x :=
  DirectLimit.Ring.of_f (f := C.connect) h x

theorem of_inc (i : ℕ) (x : C.D i) : C.of (i+1) (C.inc i x) = C.of i x := by
  have he := C.of_connect (Nat.le_succ i) x
  rwa [C.connect_succ le_rfl, C.connect_self, RingHom.comp_id] at he

@[elab_as_elim]
theorem induction {P : C.Limit → Prop} (h : ∀ i x, P (C.of i x)) (x) : P x :=
  DirectLimit.induction C.connect h x

@[elab_as_elim]
theorem induction₂ {P : C.Limit → C.Limit → Prop}
    (h : ∀ i x y, P (C.of i x) (C.of i y)) (x y) : P x y :=
  DirectLimit.induction₂ C.connect h x y

theorem compatible {B : Type*} (p : ∀ i, C.D i → B)
    (hp : ∀ i x, p (i+1) (C.inc i x) = p i x) :
    ∀ i j (h : i ≤ j) x, p j (C.connect i j h x) = p i x := by
  intro i j h x
  induction j, h using Nat.le_induction with
  | base => rw [C.connect_self]; rfl
  | succ j h ih => rw [C.connect_succ h, RingHom.comp_apply, hp, ih]

def oddProjection : C.Limit →+ C.Limit := by
  let p := fun i x => C.of i ((C.gr i).proj x)
  have he (i x) : p (i+1) (C.inc i x) = p i x := by
    unfold p
    rw [C.graded, C.of_inc]
  let F : C.Limit → C.Limit := DirectLimit.lift C.connect p
    (fun i j h x => (C.compatible p he i j h x).symm)
  have hf (i x) : F (C.of i x) = p i x := rfl
  refine AddMonoidHom.mk' F ?_
  intro x y
  induction x, y using C.induction₂ with
  | h i x y => rw [← map_add, hf, hf, hf]; unfold p; rw [map_add, map_add]

theorem proj_of (i : ℕ) (x : C.D i) :
    C.oddProjection (C.of i x) = C.of i ((C.gr i).proj x) := rfl

def grading : Grading C.Limit where
  proj := C.oddProjection
  one := by
    rw [← map_one (C.of 0), C.proj_of, (C.gr 0).one, map_zero]
  idem := by
    intro x
    induction x using C.induction with
    | h i x => rw [C.proj_of, C.proj_of, (C.gr i).idem]
  mul := by
    intro x y
    induction x, y using C.induction₂ with
    | h i x y =>
      rw [← map_mul, C.proj_of, (C.gr i).mul, map_add, map_mul, map_mul, map_sub, map_sub,
        C.proj_of, C.proj_of]

theorem of_graded (i : ℕ) : (C.gr i).Preserves C.grading (C.of i) := C.proj_of i

/-- A second family of commuting arrows defines the shift. -/
def shift (v : ∀ n, C.D n →+* C.D (n+1))
    (hv : ∀ n x, v (n+1) (C.inc n x) = C.inc (n+1) (v n x)) :
    C.Limit →+* C.Limit :=
  DirectLimit.Ring.lift C.D C.connect _ (fun n => (C.of (n+1)).comp (v n))
    (C.compatible _ (by intro i x; simp only [RingHom.comp_apply, hv, of_inc]))

theorem shift_of (v : ∀ n, C.D n →+* C.D (n+1))
    (hv : ∀ n x, v (n+1) (C.inc n x) = C.inc (n+1) (v n x)) (i x) :
    C.shift v hv (C.of i x) = C.of (i+1) (v i x) := rfl

theorem shift_graded (v : ∀ n, C.D n →+* C.D (n+1))
    (hv : ∀ n x, v (n+1) (C.inc n x) = C.inc (n+1) (v n x))
    (hg : ∀ n, (C.gr n).Preserves (C.gr (n+1)) (v n)) :
    C.grading.Preserves C.grading (C.shift v hv) := by
  intro x
  induction x using C.induction with
  | h i x => rw [C.shift_of, C.of_graded, hg, C.of_graded, C.shift_of]

end
end GradedChain
end FreeCenter
