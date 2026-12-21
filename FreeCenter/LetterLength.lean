module

public import FreeCenter.RightDerivative
public import FreeCenter.ColumnReduction

/-! The length filtration and weak algorithm for A ∗ₖ k⟨X⟩ in `base:cohn`.
Length is defined by the right coefficient operators. This avoids
assuming a normal-form theorem about the quotient. -/

@[expose] public section

namespace FreeCenter

theorem Length.LowError.comp {R : Type*} [Ring R] {d : Length R} {f g : R →+ R}
    (hf : d.LowError f) (hg : d.LowError g) (hs : ∀ a, d.size (f a) ≤ d.size a) :
    d.LowError (f.comp g) := by
  intro a b ha
  have he : a * f (g b) - f (g (a * b)) =
      (a * f (g b) - f (a * g b)) + f (a * g b - g (a * b)) := by
    rw [map_sub, sub_add_sub_cancel]
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, he]
  exact (d.add _ _).trans_lt (max_lt (hf _ _ ha) ((hs _).trans_lt (hg _ _ ha)))

namespace LetterRing

noncomputable section

open Module

variable {k A β : Type*} [Field k] [DivisionRing A] [Algebra k A]
  (b : Basis β k A) (ι : Type*)

local notation "T" => LetterRing k A ι
local notation "c₀" => coeff k A ι
local notation "X" => letter k A ι

/-- Level n is the set of polynomials of degree strictly less than n. -/
def Level : ℕ → T → Prop
  | 0, x => x = 0
  | n + 1, x => ∀ c a, Level n (cut b ι c a x)

theorem level_zero (n) : Level b ι n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => intro c a; rw [map_zero]; exact ih

variable {b ι} {n m : ℕ}

theorem Level.step {x : T} (h : Level b ι n x) : Level b ι (n+1) x := by
  induction n generalizing x with
  | zero => rw [show x = 0 from h]; exact level_zero _ _ _
  | succ n ih => exact fun c a => ih (h c a)

theorem Level.mono {x : T} (h : Level b ι n x) (le : n ≤ m) : Level b ι m x := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.step

theorem Level.add {x y : T} (hx : Level b ι n x) (hy : Level b ι n y) : Level b ι n (x + y) := by
  induction n generalizing x y with
  | zero => rw [show x = 0 from hx, show y = 0 from hy, add_zero]; rfl
  | succ n ih =>
    intro c a
    rw [map_add]
    exact ih (hx c a) (hy c a)

theorem Level.neg {x : T} (hx : Level b ι n x) : Level b ι n (-x) := by
  induction n generalizing x with
  | zero => rw [show x = 0 from hx, neg_zero]; rfl
  | succ n ih =>
    intro c a
    rw [map_neg]
    exact ih (hx c a)

/-- Coarse subadditivity suffices for existence of the filtration length. -/
theorem Level.mul {x y : T} (hx : Level b ι n x) (hy : Level b ι m y) : Level b ι (n + m) (x * y) := by
  induction m generalizing y with
  | zero => rw [show y = 0 from hy, mul_zero]; exact level_zero _ _ _
  | succ m ih =>
    intro c a
    rw [cut_mul]
    exact (ih (hy c a)).add ((hx.step _ _).mono (by omega))

variable (b ι)

theorem level_coeff (a : A) : Level b ι 1 (c₀ a) := by
  intro c i
  change delta b ι (c₀ a) c i = 0
  rw [delta_coeff]
  rfl

theorem lastVector_coeff (j : ι) (c : A) (a : ι × β) :
    ∃ r : k, lastVector b ι j c a = algebraMap k T r := by
  classical
  have hc : c ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨l, rfl⟩ := hc
    rw [lastVector, Basis.constr_basis, Finsupp.single_apply]
    by_cases h : a = (j, l)
    · exact ⟨1, by rw [ite_eq_left h, map_one]⟩
    · exact ⟨0, by rw [ite_eq_right h, map_zero]⟩
  | zero => exact ⟨0, by rw [map_zero, map_zero]; rfl⟩
  | add c d _ _ hc hd =>
    obtain ⟨r, hr⟩ := hc
    obtain ⟨s, hs⟩ := hd
    exact ⟨r + s, by rw [map_add, add_apply, hr, hs, map_add]⟩
  | smul r c _ hc =>
    obtain ⟨s, hs⟩ := hc
    exact ⟨r * s, by rw [map_smul, smul_apply, hs, Algebra.smul_def, map_mul]⟩

theorem level_letter (j : ι) : Level b ι 2 (X j) := by
  intro c a
  change Level b ι 1 (delta b ι (X j) c a)
  obtain ⟨r, hr⟩ := lastVector_coeff b ι j c a
  rw [delta_letter, hr, ← (c₀).commutes]
  exact level_coeff _ _ _

theorem finite_level (x : T) : ∃ n, Level b ι n x := by
  induction x using LetterRing.induction with
  | const a => exact ⟨1, level_coeff _ _ _⟩
  | var j => exact ⟨2, level_letter _ _ _⟩
  | add a d ha hd =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hd
    exact ⟨max n m, (hn.mono (le_max_left _ _)).add (hm.mono (le_max_right _ _))⟩
  | mul a d ha hd =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hd
    exact ⟨_, hn.mul hm⟩

open Classical in
def length : Length T where
  size x := Nat.find (finite_level b ι x)
  zero := Nat.eq_zero_of_le_zero (Nat.find_min' _ (level_zero _ _ 0))
  pos x hx := Nat.pos_of_ne_zero (fun he => hx (by
    have := Nat.find_spec (finite_level b ι x)
    rw [he] at this
    exact this))
  add x y := Nat.find_min' _ (((Nat.find_spec (finite_level b ι x)).mono (le_max_left _ _)).add
    ((Nat.find_spec (finite_level b ι y)).mono (le_max_right _ _)))

theorem level_iff (n : ℕ) (x : T) : Level b ι n x ↔ (length b ι).size x ≤ n := by
  classical
  exact ⟨fun h => Nat.find_min' (finite_level b ι x) h,
    fun h => (Nat.find_spec (finite_level b ι x)).mono h⟩

theorem cut_le (c : A) (a : ι × β) (x : T) :
    (length b ι).size (cut b ι c a x) ≤ (length b ι).size x := by
  apply (level_iff ..).mp
  have hx := (level_iff b ι _ x).mpr le_rfl
  exact hx.step c a

theorem cut_lowError (c : A) (a : ι × β) : (length b ι).LowError (cut b ι c a) := by
  intro x y hx
  rw [cut_mul, sub_add_cancel_left]
  have hp := (length b ι).pos x hx
  have he := (level_iff b ι _ x).mpr le_rfl
  generalize (length b ι).size x = n at hp he ⊢
  cases n with
  | zero => omega
  | succ n => exact Nat.lt_succ_of_le ((level_iff ..).mp (he _ _).neg)

/-- Repeatedly remove a final letter with a nonzero prefix. If none
exists, the reconstruction formula shows that x is a nonzero coefficient. -/
theorem detect (n : ℕ) {x : T} (hn : Level b ι n x) (hx : x ≠ 0) :
    ∃ f : T →+ T, IsUnit (f x) ∧ (length b ι).LowError f ∧
      ∀ a, (length b ι).size (f a) ≤ (length b ι).size a := by
  induction n generalizing x with
  | zero => exact (hx hn).elim
  | succ n ih =>
    by_cases hz : delta b ι x 1 = 0
    · have h := constant_of_delta_zero b ι hz
      have ha : aug k A ι x ≠ 0 := fun he => hx (h.trans (by rw [he, map_zero]))
      have hu : IsUnit x := h.symm ▸ (isUnit_iff_ne_zero.mpr ha).map c₀
      refine ⟨AddMonoidHom.id T, hu, ?_, fun _ => le_rfl⟩
      intro a z ha
      change (length b ι).size (a * z - a * z) < _
      rw [sub_self, (length b ι).zero]
      exact (length b ι).pos _ ha
    obtain ⟨a, ha⟩ : ∃ a : ι × β, cut b ι 1 a x ≠ 0 := by
      by_contra! h
      exact hz (Finsupp.ext (fun a => h a))
    obtain ⟨f, hf, he, hs⟩ := ih (hn 1 a) ha
    exact ⟨f.comp (cut b ι 1 a), hf, he.comp (cut_lowError _ _ _ _) hs,
      fun z => (hs _).trans (cut_le _ _ _ _ z)⟩

/-- The weak algorithm proves the matrix input for the actual ring
A ∗ₖ k⟨X⟩, over an arbitrary centrally embedded field. -/
theorem rankSplit (k A ι : Type*) [Field k] [DivisionRing A] [Algebra k A] :
    RankSplit (LetterRing k A ι) := by
  let b := Basis.ofVectorSpace k A
  apply (length b ι).rankSplit
  intro x hx
  obtain ⟨n, hn⟩ := finite_level b ι x
  obtain ⟨f, hf, he, _⟩ := detect b ι n hn hx
  exact ⟨f, hf, he⟩

end
end LetterRing
end FreeCenter
