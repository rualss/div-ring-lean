module

public import FreeCenter.Alternating.Pair

/-! The length filtration and the two possible last letters.
A description by a single scalar in each direction for
`lem:amalgam` and `prop:division`, lines 797–834. -/

@[expose] public section

namespace FreeCenter

open Amalgam MulOpposite

universe u v w

noncomputable section

namespace Alternating

variable {E : Type u} {R : Type v} [DivisionRing E] [Ring R] [Nontrivial R]
  (T : Alternating E R)

variable {n m : ℕ} {i : Bool} {x y : R}

def column : R →+ (Unit → R) := AddMonoidHom.mk' (fun a _ => a) (fun _ _ => rfl)

def layer (n : ℕ) := (T.P.layer Unit n).comap column
def ending (n : ℕ) (i : Bool) := (T.P.endLayer Unit n i).comap column

omit [Nontrivial R] in
theorem layer_zero : T.layer 0 = T.P.K.toAddSubgroup := by
  ext x
  exact T.P.mem_base

omit [Nontrivial R] in
theorem ending_zero (i) : T.ending 0 i = ⊥ := by
  ext x
  change (fun _ : Unit => x) ∈ (⊥ : AddSubgroup (Unit → R)) ↔ x ∈ (⊥ : AddSubgroup R)
  simp [funext_iff]

omit [Nontrivial R] in
theorem le_layer (n i) : T.ending n i ≤ T.layer n := fun _ h => T.P.end_le _ _ _ h

omit [Nontrivial R] in
theorem le_ending (n i) : T.layer n ≤ T.ending (n+1) i := fun _ h => T.P.le_end_succ _ _ _ h

omit [Nontrivial R] in
theorem mono : Monotone T.layer := fun _ _ h _ hx => T.P.layer_mono _ h hx

omit [Nontrivial R] in
theorem lower (h : n < m) (i) : T.layer n ≤ T.ending m i :=
  fun _ hx => T.P.end_mono _ i h (T.P.le_end_succ _ _ _ hx)

omit [Nontrivial R] in
theorem finite (x : R) : ∃ n, x ∈ T.layer n := T.P.finite_height (column x)

omit [Nontrivial R] in
theorem base_layer (n) (a : E) : T.base a ∈ T.layer n :=
  T.mono (Nat.zero_le n) (by rw [layer_zero]; exact T.in_base _)

omit [Nontrivial R] in
theorem one_layer (n) : (1 : R) ∈ T.layer n := (map_one T.base) ▸ T.base_layer n 1

omit [Nontrivial R] in
theorem join (i : Bool) (hx : x ∈ T.layer (n+1)) :
    ∃ a ∈ T.ending (n+1) i, ∃ b ∈ T.ending (n+1) (!i), a+b = x := by
  change column x ∈ T.P.layer Unit (n+1) at hx
  rw [T.P.layer_succ _ _ i, AddSubgroup.mem_sup] at hx
  obtain ⟨a,ha,b,hb,he⟩ := hx
  have hc (z : Unit → R) : column (z ()) = z := by funext j; cases j; rfl
  exact ⟨a (), (show column (a ()) ∈ T.P.endLayer Unit (n+1) i from (hc a).symm ▸ ha),
    b (), (show column (b ()) ∈ T.P.endLayer Unit (n+1) (!i) from (hc b).symm ▸ hb),
    congrFun he ()⟩

theorem inter (hx : x ∈ T.ending (n+1) i) (hy : x ∈ T.ending (n+1) (!i)) :
    x ∈ T.layer n := by
  have he : column x ∈ T.P.endLayer Unit (n+1) i ⊓ T.P.endLayer Unit (n+1) (!i) := ⟨hx,hy⟩
  rw [T.P.end_inter] at he
  exact he

omit [Nontrivial R] in
theorem append (hx : x ∈ T.layer n) (hy : y ∈ T.P.side i) :
    x*y ∈ T.ending (n+1) i :=
  mem_extend (x := column x) hx hy

omit [Nontrivial R] in
theorem preserve (hx : x ∈ T.ending n i) (hy : y ∈ T.P.side i) :
    x*y ∈ T.ending n i := T.P.end_stable _ _ _ (column x) hx _ hy

omit [Nontrivial R] in
theorem scale (hx : x ∈ T.layer n) (a) : x * T.base a ∈ T.layer n :=
  T.P.layer_stable _ _ (column x) hx _ (T.in_base a)

theorem grow (hx : x ∈ T.layer n) (hn : x ∉ T.ending n i)
    (hy : y ∈ T.P.side i) (ho : y ∉ T.P.K) : x*y ∉ T.ending (n+1) (!i) :=
  (T.P.grow (x := column x) hx hn hy ho).2

omit [Nontrivial R] in
theorem ending_induction {C : R → Prop}
    (mem : ∀ a ∈ T.layer n, ∀ b ∈ T.P.side i, C (a*b))
    (zero : C 0) (add : ∀ a b, C a → C b → C (a+b)) (neg : ∀ a, C a → C (-a))
    (hx : x ∈ T.ending (n+1) i) : C x := by
  suffices h : ∀ v ∈ Amalgam.extend (T.P.side i) (T.P.layer Unit n), C (v ()) from
    h (column x) hx
  intro v hv
  induction hv using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hz
    exact mem (a ()) (show column (a ()) ∈ T.P.layer Unit n from
      (show column (a ()) = a by funext j; cases j; rfl).symm ▸ ha) b hb
  | zero => exact zero
  | add z t _ _ hz ht => exact add _ _ hz ht
  | neg z _ hz => exact neg _ hz

/-- The alternating word of length n with final side i. At length
zero both choices stand for the empty word. -/
def word : ℕ → Bool → R
  | 0, _ => 1
  | n+1, i => word n (!i) * T.s i

theorem word_height (n i) : T.word n i ∈ T.layer n ∧ T.word n i ∉ T.ending n (!i) := by
  induction n generalizing i with
  | zero => exact ⟨T.one_layer _,by rw [T.ending_zero]; exact one_ne_zero⟩
  | succ n ih =>
    obtain ⟨h,h'⟩ := ih (!i)
    rw [Bool.not_not] at h'
    exact ⟨T.le_layer _ i (T.append h (T.mem _)), T.grow h h' (T.mem _) (T.outside _)⟩

theorem word_end (n i) : T.word (n+1) i ∈ T.ending (n+1) i :=
  T.append (T.word_height n (!i)).1 (T.mem i)

theorem coeff_zero {a : E} (h : T.word n i * T.base a ∈ T.ending n (!i)) : a = 0 := by
  by_contra hn
  have he := T.preserve h (T.base_mem _ a⁻¹)
  rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hn,map_one,mul_one] at he
  exact (T.word_height _ _).2 he

end Alternating
end
end FreeCenter
