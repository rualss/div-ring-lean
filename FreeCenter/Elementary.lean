module

public import FreeCenter.Division
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Order.Ideal

/-! Elementary inclusions in `def:subrings` and the model-theoretic
deductions in `prop:limit`(d), lines 752–765. -/

@[expose] public section

namespace FreeCenter

open FirstOrder

variable {E B : Type*} [DivisionRing E] [DivisionRing B]

/-- §1, line 145. The given ring map, with its precise underlying function,
is elementary in the full first-order language of rings. -/
def RingElementary (i : E →+* B) : Prop :=
  let _ := FirstOrder.Ring.compatibleRingOfRing E
  let _ := FirstOrder.Ring.compatibleRingOfRing B
  ∀ ⦃n : ℕ⦄ (φ : Language.ring.Formula (Fin n)) (x : Fin n → E),
    φ.Realize (i ∘ x) ↔ φ.Realize x

/-- The finite-parameter conjugation property of `prop:limit`(d).
Only one target element at a time is needed. -/
def MovesInto (i : E →+* B) : Prop :=
  ∀ (X : Set E), X.Finite → ∀ y : B, ∃ u : Bˣ,
    (∀ x ∈ X, ad u (i x) = i x) ∧ ∃ x : E, ad u y = i x

variable {i : E →+* B}

/-- Elementarity also gives transfer for formulas with *arbitrary* variable
types by Mathlib's finite free-variable restriction. -/
theorem RingElementary.realize (h : RingElementary i) {α : Type*}
    (φ : Language.ring.Formula α) (x : α → E) :
    let _ := FirstOrder.Ring.compatibleRingOfRing E
    let _ := FirstOrder.Ring.compatibleRingOfRing B
    φ.Realize (i ∘ x) ↔ φ.Realize x := by
  let _ := FirstOrder.Ring.compatibleRingOfRing E
  let _ := FirstOrder.Ring.compatibleRingOfRing B
  exact (⟨i, h⟩ : Language.ring.ElementaryEmbedding E B).map_formula φ x

/-- Tarski–Vaught in `prop:limit`, lines 758–760. Conjugation is a ring
automorphism so it preserves even formulas with further quantifiers. -/
theorem MovesInto.elementary (h : MovesInto i) : RingElementary i := by
  let _ := FirstOrder.Ring.compatibleRingOfRing E
  let _ := FirstOrder.Ring.compatibleRingOfRing B
  let f : Language.ring.Embedding E B :=
    { toEmbedding := ⟨i, i.injective⟩
      map_fun' := by
        intro n g x
        cases g <;> simp
      map_rel' := by intro n r; cases r }
  apply f.isElementary_of_exists
  intro n φ x a ha
  obtain ⟨u, hu, b, hb⟩ := h (Set.range x) (Set.finite_range _) a
  let e : Language.ring.Equiv B B :=
    FirstOrder.Ring.languageEquivEquivRingEquiv.symm (ad u)
  have he : e ∘ (f ∘ x) = f ∘ x := funext fun j => hu (x j) ⟨j, rfl⟩
  have he' : e a = f b := hb
  have hφ := (Language.StrongHomClass.realize_boundedFormula e φ).mpr ha
  rw [Unique.eq_default (e ∘ default), Fin.comp_snoc, he, he'] at hφ
  exact ⟨b, hφ⟩

open Order

/-- Finite graphs that agree with the given inclusion followed by one
inner automorphism. -/
private abbrev Piece (i : E →+* B) :=
  {s : Finset (E × B) // ∃ u : Bˣ, ∀ p ∈ s, ad u (i p.1) = p.2}

private def cofinalPieces (h : MovesInto i) (p : E × B) : Cofinal (Piece i) where
  carrier := {s | (∃ b, (p.1, b) ∈ s.val) ∧ (∃ a, (a, p.2) ∈ s.val)}
  isCofinal := by
    classical
    intro s
    obtain ⟨u, hu⟩ := s.prop
    obtain ⟨g, hg, a, ha⟩ := h _ (s.val.finite_toSet.image Prod.fst) (ad u⁻¹ p.2)
    let w := u * g⁻¹
    have old (q : E × B) (hq : q ∈ s.val) : ad w (i q.1) = q.2 := by
      have hq' := hg q.1 ⟨q, hq, rfl⟩
      have hfix : ad g⁻¹ (i q.1) = i q.1 := by
        conv_lhs => rw [← hq', ← ad_mul, inv_mul_cancel, ad_one]
      rw [show w = u * g⁻¹ from rfl, ad_mul, hfix, hu q hq]
    have new : ad w (i a) = p.2 := by
      rw [← ha, ← ad_mul, ← ad_mul, show w * g = u by exact inv_mul_cancel_right _ _,
        mul_inv_cancel, ad_one]
    let b := ad w (i p.1)
    let t := insert (p.1, b) (insert (a, p.2) s.val)
    have ht : ∀ q ∈ t, ad w (i q.1) = q.2 := by
      intro q hq
      simp only [t, Finset.mem_insert] at hq
      rcases hq with rfl | rfl | hq
      · rfl
      · exact new
      · exact old q hq
    refine ⟨⟨t, w, ht⟩, ⟨⟨b, Finset.mem_insert_self _ _⟩,
      ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩, ?_⟩
    exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)

/-- Countable back-and-forth in `prop:limit`(d). One can adjust the inverse
image of each new b while fixing the old domain pointwise. This yields
a ring equivalence locally given by conjugating the inclusion. -/
theorem MovesInto.equiv [Countable B] (h : MovesInto i) :
    ∃ e : E ≃+* B, ∀ S : Set E, S.Finite → ∃ u : Bˣ, ∀ x ∈ S, e x = ad u (i x) := by
  classical
  have : Countable E := i.injective.countable
  cases nonempty_encodable (E × B)
  let p₀ : Piece i := ⟨∅, 1, by simp⟩
  let I := idealOfCofinals p₀ (cofinalPieces h)
  let R (x : E) (y : B) : Prop := ∃ s ∈ I, (x, y) ∈ s.val
  have dom (x : E) : ∃ y, R x y := by
    obtain ⟨s, ⟨⟨y, hy⟩, _⟩, hs⟩ := cofinal_meets_idealOfCofinals p₀ (cofinalPieces h) (x, 0)
    exact ⟨y, s, hs, hy⟩
  have ran (y : B) : ∃ x, R x y := by
    obtain ⟨s, ⟨_, ⟨x, hx⟩⟩, hs⟩ := cofinal_meets_idealOfCofinals p₀ (cofinalPieces h) (0, y)
    exact ⟨x, s, hs, hx⟩
  choose f hf using dom
  have unique {x : E} {y : B} (hr : R x y) : f x = y := by
    obtain ⟨s, hs, hxs⟩ := hf x
    obtain ⟨t, ht, hxt⟩ := hr
    obtain ⟨v, _, sv, tv⟩ := I.directed s hs t ht
    obtain ⟨u, hu⟩ := v.prop
    exact (hu (x, f x) (sv hxs)).symm.trans (hu (x, y) (tv hxt))
  have lift (S : Set E) (hS : S.Finite) : ∃ s ∈ I, ∀ x ∈ S, (x, f x) ∈ s.val := by
    induction S, hS using Set.Finite.induction_on with
    | empty => obtain ⟨s, hs⟩ := I.nonempty; exact ⟨s, hs, by simp⟩
    | @insert x S _ _ ih =>
      obtain ⟨s, hs, hxs⟩ := hf x
      obtain ⟨t, ht, ht'⟩ := ih
      obtain ⟨v, hv, sv, tv⟩ := I.directed s hs t ht
      refine ⟨v, hv, ?_⟩
      rintro y (rfl | hy)
      · exact sv hxs
      · exact tv (ht' _ hy)
  have he (S : Set E) (hS : S.Finite) : ∃ u : Bˣ, ∀ x ∈ S, f x = ad u (i x) := by
    obtain ⟨s, _, hs⟩ := lift S hS
    obtain ⟨u, hu⟩ := s.prop
    exact ⟨u, fun x hx => (hu (x, f x) (hs _ hx)).symm⟩
  have inj : Function.Injective f := by
    intro x y heq
    obtain ⟨u, hu⟩ := he {x, y} (by simp)
    rw [hu x (by simp), hu y (by simp)] at heq
    exact i.injective ((ad u).injective heq)
  have surj : Function.Surjective f := fun y => (ran y).imp fun _ hxy => unique hxy
  refine ⟨⟨Equiv.ofBijective f ⟨inj, surj⟩, ?_, ?_⟩, he⟩
  · intro x y
    change f (x * y) = f x * f y
    obtain ⟨u, hu⟩ := he {x, y, x * y} (by simp)
    rw [hu (x * y) (by simp), hu x (by simp), hu y (by simp), map_mul, map_mul]
  · intro x y
    change f (x + y) = f x + f y
    obtain ⟨u, hu⟩ := he {x, y, x + y} (by simp)
    rw [hu (x + y) (by simp), hu x (by simp), hu y (by simp), map_add, map_add]

/-- The back-and-forth is over k. It fixes every central scalar even if
the prescribed set of scalars is infinite. -/
theorem MovesInto.equiv_over (k : Type*) [Field k] [Algebra k E] [Algebra k B]
    [Countable B] (h : MovesInto i)
    (hi : ∀ a : k, i (algebraMap k E a) = algebraMap k B a) :
    ∃ e : E ≃+* B, ∀ a : k, e (algebraMap k E a) = algebraMap k B a := by
  obtain ⟨e, he⟩ := h.equiv
  refine ⟨e, fun a => ?_⟩
  obtain ⟨u, hu⟩ := he {algebraMap k E a} (Set.finite_singleton _)
  rw [hu _ rfl, hi, ad_eq_iff]
  exact (Algebra.commutes a _).symm

end FreeCenter
