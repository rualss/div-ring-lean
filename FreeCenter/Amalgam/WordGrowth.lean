module

public import FreeCenter.Amalgam.Intersection
public import Mathlib.RingTheory.Algebraic.Defs

/-! Growth of reduced products and their powers for `base:cohn`
and `lem:ec`(b). -/

@[expose] public section

namespace FreeCenter.Amalgam.Pair

variable {R : Type*} [Ring R] (P : Pair R)

theorem inverse_in_base {a : R} (ha : a ∈ P.K) (hn : a ≠ 0) :
    ∃ b ∈ P.K, a*b = (1 : R) := by
  let c : P.K := ⟨a, ha⟩
  have hc := (P.div c).resolve_right (fun h => hn (congrArg Subtype.val h))
  exact ⟨((↑hc.unit⁻¹ : P.K) : R), (↑hc.unit⁻¹ : P.K).prop,
    congrArg Subtype.val hc.unit.mul_inv⟩

theorem mem_base {v : Unit → R} : v ∈ P.layer Unit 0 ↔ v () ∈ P.K := by
  constructor
  · intro h
    by_cases hz : v () = 0
    · rw [hz]; exact zero_mem _
    exact (h () hz).2
  · intro h
    rintro ⟨⟩ _
    exact ⟨trivial, h⟩

variable [Nontrivial R]

/-- A right K-linear functional on columns separating a vector from
a given K-subspace. Encode its values as one-entry columns. -/
theorem functional {m : Type} {Y : AddSubgroup (m → R)} (hy : Stable P.K Y)
    {x : m → R} (hx : x ∉ Y) :
    ∃ p : (m → R) →+ (Unit → R), Respects P.K p ∧ (∀ y, p y () ∈ P.K) ∧
      (∀ y ∈ Y, p y = 0) ∧ p x () = 1 := by
  let T : (Unit → R) →+ (m → R) :=
    AddMonoidHom.mk' (fun v => x ▷ v ()) (fun u v => right_add _ _ _)
  have ht : Respects P.K T := fun _ _ _ => right_mul _ _ _
  have hr (v : Unit → R) (hv : v ∈ P.layer Unit 0) (he : T v ∈ Y) : v ∈ (⊥ : AddSubgroup _) := by
    rw [AddSubgroup.mem_bot]
    funext a
    cases a
    by_contra hn
    obtain ⟨b, hb, h⟩ := P.inverse_in_base (P.mem_base.mp hv) hn
    have hu : x ▷ v () ▷ b ∈ Y := hy _ he b hb
    rw [← right_mul, h, right_one] at hu
    exact hx hu
  obtain ⟨p, hp, him, hz, he⟩ := projection P.K P.div (P.layer_stable Unit 0) hy T ht hr
  have he' := he (fun _ => 1) (P.mem_base.mpr P.K.one_mem)
  rw [AddSubgroup.mem_bot, sub_eq_zero, show T (fun _ => 1) = x from right_one x] at he'
  exact ⟨p, hp, fun y => P.mem_base.mp (him y), hz, congrFun he' ()⟩

/-- Appending an element outside the common division ring to a word
whose highest part does not end on that side strictly increases length. -/
theorem grow {m : Type} [Fintype m] {i : Bool} {d : ℕ} {x : m → R}
    (hx : x ∈ P.layer m d) (hn : x ∉ P.endLayer m d i)
    {a : R} (ha : a ∈ P.side i) (hk : a ∉ P.K) :
    x ▷ a ∈ P.layer m (d+1) ∧ x ▷ a ∉ P.endLayer m (d+1) (!i) := by
  classical
  refine ⟨P.end_le m (d+1) i (mem_extend hx ha), ?_⟩
  intro he
  obtain ⟨p, hp, him, hz, hp₁⟩ := P.functional ((P.end_stable m d i).restrict (P.le i)) hn
  obtain ⟨δ, h₀, hg, hd⟩ := P.separate i p hp
  obtain ⟨h₁, h₂⟩ := P.correction_zero i p δ h₀ hg hd d hz
  have h : δ (x ▷ a) + p (x ▷ a) = (δ x + p x) ▷ a := hg x a ha
  rw [h₂ _ he, h₁ _ hx, zero_add, zero_add] at h
  have hu := him (x ▷ a)
  rw [h, right_apply, hp₁, one_mul] at hu
  exact hk hu

/-- Alternating powers of a pair of elements outside K have length 2n. -/
theorem power_growth {a b : R} (ha : a ∈ P.side false) (hb : b ∈ P.side true)
    (ha' : a ∉ P.K) (hb' : b ∉ P.K) (n : ℕ) :
    (fun _ : Unit => (a*b)^n) ∈ P.layer Unit (2*n) ∧
      (fun _ : Unit => (a*b)^n) ∉ P.endLayer Unit (2*n) false := by
  induction n with
  | zero =>
    rw [mul_zero, pow_zero]
    refine ⟨P.mem_base.mpr (one_mem _), ?_⟩
    exact fun h => one_ne_zero (congrFun (AddSubgroup.mem_bot.mp h) ())
  | succ n ih =>
    obtain ⟨hm, hn⟩ := P.grow ih.1 ih.2 ha ha'
    have h := P.grow hm hn hb hb'
    rw [pow_succ, ← mul_assoc, Nat.mul_succ]
    exact h

/-- Independence of alternating powers with arbitrary right K-coefficients. -/
theorem no_relation {a b : R} (ha : a ∈ P.side false) (hb : b ∈ P.side true)
    (ha' : a ∉ P.K) (hb' : b ∉ P.K)
    (c : ℕ → R) (hc : ∀ i, c i ∈ P.K) {n : ℕ} (hn : c n ≠ 0) :
    ∑ i ∈ Finset.range (n+1), (a*b)^i * c i ≠ 0 := by
  intro he
  rw [Finset.sum_range_succ, add_eq_zero_iff_eq_neg'] at he
  let u := P.endLayer Unit (2*n) false
  have hlow : (fun _ : Unit => ∑ i ∈ Finset.range n, (a*b)^i * c i) ∈ u := by
    have hs (i : ℕ) (hi : i ∈ Finset.range n) : (fun _ : Unit => (a*b)^i * c i) ∈ u := by
      have h := (P.layer_stable Unit (2*i)) _ (P.power_growth ha hb ha' hb' i).1 _ (hc i)
      have := Finset.mem_range.mp hi
      exact P.end_mono _ false (show 2*i+1 ≤ 2*n by omega) (P.le_end_succ _ _ _ h)
    have heq : (fun _ : Unit => ∑ i ∈ Finset.range n, (a*b)^i * c i) =
        ∑ i ∈ Finset.range n, fun _ : Unit => (a*b)^i * c i := by
      funext a
      rw [Finset.sum_apply]
    rw [heq]
    exact u.sum_mem hs
  obtain ⟨v, hv, he'⟩ := P.inverse_in_base (hc n) hn
  have high : (fun _ : Unit => (a*b)^n * c n) ∈ u := by
    rw [he]; exact u.neg_mem hlow
  have hh := P.end_stable Unit (2*n) false _ high v (P.le _ hv)
  have hmul : (fun _ : Unit => (a*b)^n * c n) ▷ v = fun _ => (a*b)^n := by
    funext j
    rw [right_apply, mul_assoc, he', mul_one]
  rw [hmul] at hh
  exact (P.power_growth ha hb ha' hb' n).2 hh

end FreeCenter.Amalgam.Pair

namespace FreeCenter.Amalgam

universe u v
variable {k : Type*} {A : Type u} {B : Type v} [Field k] [DivisionRing A] [DivisionRing B] [Algebra k A] [Algebra k B]

/-- Jointly embed two arbitrary division k-algebras so that every
alternating product of two nonscalars is transcendental over k.
This includes the two-copy case used in `lem:ec`(b). -/
theorem alternating_extension :
    ∃ (W : Type (max u v)) (_ : DivisionRing W) (_ : Algebra k W)
      (i : A →ₐ[k] W) (j : B →ₐ[k] W),
      ∀ a b, a ∉ (algebraMap k A).fieldRange → b ∉ (algebraMap k B).fieldRange →
        Transcendental k (i a * j b) := by
  let f := algebraMap k A
  let g := algebraMap k B
  let _ := algebra f g k (fun a => ⟨a, rfl, rfl⟩)
  let i : A →ₐ[k] (model f g).D := { toRingHom := inLeft f g, commutes' _ := rfl }
  let j : B →ₐ[k] (model f g).D :=
    { toRingHom := inRight f g, commutes' a := (agree f g a).symm }
  refine ⟨_, inferInstance, inferInstance, i, j, ?_⟩
  intro a b ha hb
  let P := pair f g
  let l := left f g a
  let r := rightMap f g b
  have hl : l ∉ P.K := by
    rintro ⟨c, hc⟩
    exact ha ⟨c, left_injective f g hc⟩
  have hr : r ∉ P.K := by
    rintro ⟨c, hc⟩
    exact hb ⟨c, right_injective f g ((identify f g c).symm.trans hc)⟩
  rintro ⟨p, hp, he⟩
  let c (n) := left f g (f (p.coeff n))
  have hcn : c p.natDegree ≠ 0 := by
    unfold c
    rw [Polynomial.coeff_natDegree, map_ne_zero_iff _ (left_injective f g),
      map_ne_zero_iff _ f.injective, Polynomial.leadingCoeff_ne_zero]
    exact hp
  apply P.no_relation (a := l) (b := r) ((left f g).mem_range_self _)
    ((rightMap f g).mem_range_self _) hl hr c (fun n => ⟨p.coeff n, rfl⟩) hcn
  apply (full f g).injective
  rw [map_sum, map_zero]
  rw [Polynomial.aeval_eq_sum_range] at he
  refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) he
  rw [map_mul, map_pow, map_mul, Algebra.smul_def, Algebra.commutes]
  rfl

end FreeCenter.Amalgam
