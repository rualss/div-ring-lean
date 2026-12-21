module

public import FreeCenter.Division
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.SetTheory.Ordinal.Univ
import Mathlib.Logic.Small.Set

/-! Finite systems over a division ring (`def:ec`, lines 147–150).
Parameters are on the left of the sum of variable types. -/

@[expose] public section

namespace FreeCenter

universe u v w

open FirstOrder

variable {V : Type u} {W : Type v} {U : Type w} {ι : Type*}

/-- A term in the first-order ring language with coefficients in V.
Multiplication is ordered. -/
abbrev Term (V ι : Type*) := Language.ring.Term (V ⊕ ι)

namespace Term

def param (a : V) : Term V ι := Language.Term.var (Sum.inl a)
def var (a : ι) : Term V ι := Language.Term.var (Sum.inr a)

variable [DivisionRing V] [DivisionRing W] [DivisionRing U]

def eval (i : V →+* W) (x : ι → W) (t : Term V ι) : W :=
  let _ := FirstOrder.Ring.compatibleRingOfRing W
  Language.Term.realize (Sum.elim i x) t

variable (i : V →+* W) (x : ι → W)

@[simp] theorem eval_param (a : V) : eval i x (param a) = i a := rfl
@[simp] theorem eval_var (a : ι) : eval i x (var a) = x a := rfl
@[simp] theorem eval_zero : eval i x 0 = 0 := rfl
@[simp] theorem eval_one : eval i x 1 = 1 := rfl
@[simp] theorem eval_add (s t : Term V ι) : eval i x (s + t) = eval i x s + eval i x t := rfl
@[simp] theorem eval_mul (s t : Term V ι) : eval i x (s * t) = eval i x s * eval i x t := rfl
@[simp] theorem eval_neg (t : Term V ι) : eval i x (-t) = -eval i x t := rfl

/-- Evaluation commutes with inclusion into a larger division ring. -/
theorem eval_comp (j : W →+* U) (t : Term V ι) :
    eval (j.comp i) (j ∘ x) t = j (eval i x t) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing W
  let _ := FirstOrder.Ring.compatibleRingOfRing U
  let f : Language.ring.Embedding W U :=
    { toEmbedding := ⟨j, j.injective⟩
      map_fun' := by intro n g y; cases g <;> simp
      map_rel' := by intro n r; cases r }
  have he : Sum.elim (j.comp i) (j ∘ x) = f ∘ Sum.elim i x := by
    funext a
    cases a <;> rfl
  unfold eval
  rw [he, Language.HomClass.realize_term]
  rfl

/-- Replace coefficients by their images under i. -/
def map (t : Term V ι) : Term W ι :=
  Language.Term.relabel (Sum.map i id) t

theorem eval_map (j : W →+* U) (y : ι → U) (t : Term V ι) :
    eval j y (map i t) = eval (j.comp i) y t := by
  let _ := FirstOrder.Ring.compatibleRingOfRing U
  have he : Sum.elim j y ∘ Sum.map i id = Sum.elim (j.comp i) y := by
    funext a
    cases a <;> rfl
  unfold eval map
  rw [Language.Term.realize_relabel, he]

end Term

/-- A finite system of equations and inequations. Each pair is a left and
a right term. The empty system and empty tuples are allowed. -/
structure System (V ι : Type*) where
  eqs : Set (Term V ι × Term V ι)
  neqs : Set (Term V ι × Term V ι)
  finite_eqs : eqs.Finite
  finite_neqs : neqs.Finite

namespace System

variable [DivisionRing V] [DivisionRing W] [DivisionRing U]

def Solved (S : System V ι) (i : V →+* W) (x : ι → W) : Prop :=
  (∀ p ∈ S.eqs, Term.eval i x p.1 = Term.eval i x p.2) ∧
  ∀ p ∈ S.neqs, Term.eval i x p.1 ≠ Term.eval i x p.2

theorem solved_comp (S : System V ι) (i : V →+* W) (j : W →+* U) (x : ι → W) :
    S.Solved (j.comp i) (j ∘ x) ↔ S.Solved i x := by
  simp only [Solved, Term.eval_comp, j.injective.eq_iff, ne_eq]

def map (S : System V ι) (i : V →+* W) : System W ι where
  eqs := Prod.map (Term.map i) (Term.map i) '' S.eqs
  neqs := Prod.map (Term.map i) (Term.map i) '' S.neqs
  finite_eqs := S.finite_eqs.image _
  finite_neqs := S.finite_neqs.image _

theorem solved_map (S : System V ι) (i : V →+* W) (j : W →+* U) (x : ι → U) :
    (S.map i).Solved j x ↔ S.Solved (j.comp i) x := by
  simp only [Solved, map, Set.forall_mem_image, Prod.map_fst, Prod.map_snd, Term.eval_map]

end System

variable (k : Type*) [Field k] [DivisionRing V] [DivisionRing W] [Algebra k V]

/-- The extension is required to preserve centrality only for k. -/
def CentralOver (i : V →+* W) : Prop :=
  ∀ (a : k) (w : W), i (algebraMap k V a) * w = w * i (algebraMap k V a)

/-- `def:ec`. The bound on the universe of W can be removed:
see `EC.transfer` below. No cardinality assumption on V is imposed. -/
def EC (V : Type u) [DivisionRing V] [Algebra k V] : Prop :=
  ∀ (W : Type u) [DivisionRing W] (i : V →+* W), CentralOver k i →
    ∀ (ι : Type) [Finite ι] (S : System V ι) (x : ι → W), S.Solved i x →
      ∃ y : ι → V, S.Solved (RingHom.id V) y

/-- The set T in §1 always refers to transcendence over the specified k. -/
def transcendentals (V : Type*) [DivisionRing V] [Algebra k V] : Set V :=
  {x | Transcendental k x}

open Cardinal in
/-- A small set of elements generates a small division ring. -/
theorem small_closure (X : Set W) [hs : Small.{u} X] : Small.{u} (Subfield.closure X) := by
  obtain ⟨c, hc⟩ := small_iff_exists_lift_mk_le_lift.mp hs
  apply small_of_lift_mk_le_lift (c := max c ℵ₀)
  refine (lift_le.mpr (Subfield.cardinalMk_closure_le_max X)).trans ?_
  rw [lift_max, lift_max, lift_aleph0, lift_aleph0]
  exact max_le_max hc le_rfl

/-- Factor the inclusion and a tuple through an extension living in the
universe of V, regardless of the size of the original W. -/
theorem small_extension (i : V →+* W) {ι : Type} (x : ι → W) :
    ∃ (U : Type u) (_ : DivisionRing U) (j : V →+* U) (f : U →+* W) (y : ι → U),
      f.comp j = i ∧ f ∘ y = x ∧ f.fieldRange = Subfield.closure (Set.range i ∪ Set.range x) := by
  let A := Subfield.closure (Set.range i ∪ Set.range x)
  have : Small.{u} A := small_closure _
  let e := (equivShrink.{u} A).symm
  let _ := e.divisionRing
  let r : Shrink.{u} A ≃+* A := e.ringEquiv
  let i' := i.codRestrict A (fun a => Subfield.subset_closure (Or.inl ⟨a, rfl⟩))
  let x' (a : ι) : A := ⟨x a, Subfield.subset_closure (Or.inr ⟨a, rfl⟩)⟩
  refine ⟨Shrink.{u} A, inferInstance, r.symm.toRingHom.comp i', A.subtype.comp r.toRingHom,
    r.symm ∘ x', ?_, ?_, ?_⟩
  · ext a
    change (r (r.symm (i' a)) : A).val = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  · funext a
    change (r (r.symm (x' a)) : A).val = _
    rw [RingEquiv.apply_symm_apply]
  · change (A.subtype.comp r.toRingHom).fieldRange = A
    rw [← RingHom.map_fieldRange, RingHom.fieldRange_eq_top_iff.mpr r.surjective,
      Subfield.map_top, Subfield.fieldRange_subtype]

variable {k}

/-- `def:ec` with an arbitrary extension universe, including the case of
Theorem C. No restriction on the cardinality of W survives. -/
theorem EC.transfer (h : EC k V) (i : V →+* W) (hi : CentralOver k i)
    {ι : Type} [Finite ι] (S : System V ι) (x : ι → W) (hx : S.Solved i x) :
    ∃ y : ι → V, S.Solved (RingHom.id V) y := by
  obtain ⟨U, _, j, f, y, he, he', _⟩ := small_extension i x
  have hj : CentralOver k j := by
    intro a b
    apply f.injective
    rw [map_mul, map_mul, ← RingHom.comp_apply, he]
    exact hi a _
  apply h U j hj ι S y
  rwa [← S.solved_comp j f, he, he']

/-- EC passes to k-isomorphic division rings, as used in `prop:limit`(d). -/
theorem EC.of_equiv [Algebra k W] (h : EC k V) (e : V ≃+* W)
    (he : ∀ a : k, e (algebraMap k V a) = algebraMap k W a) : EC k W := by
  intro U _ j hj ι _ S x hx
  have hc : CentralOver k (j.comp e.toRingHom) := by
    intro a b
    change j (e (algebraMap k V a)) * b = b * j (e (algebraMap k V a))
    rw [he]
    exact hj a b
  have hf : e.toRingHom.comp e.symm.toRingHom = RingHom.id W := by
    ext a
    exact e.apply_symm_apply a
  have hx' : (S.map e.symm.toRingHom).Solved (j.comp e.toRingHom) x := by
    rwa [System.solved_map, RingHom.comp_assoc, hf, RingHom.comp_id]
  obtain ⟨y, hy⟩ := h.transfer _ hc _ x hx'
  refine ⟨e ∘ y, ?_⟩
  rw [System.solved_map, RingHom.id_comp] at hy
  have := (S.solved_comp e.symm.toRingHom e.toRingHom y).mpr hy
  rwa [hf] at this

end FreeCenter
