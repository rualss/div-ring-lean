module

public import FreeCenter.Positive
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.Group.TypeTags.Basic

/-! The two distinct generation assertions of `thm:gen`, lines 1006–1020. -/

@[expose] public section

namespace FreeCenter

variable {G : Type*} [Group G] (χ : G →* Multiplicative ℤ)

/-- The integer value of the degree map χ in `thm:main`(ii). -/
def degree (x : G) : ℤ := (χ x).toAdd

@[simp] theorem degree_one : degree χ 1 = 0 := by simp [degree]

@[simp] theorem degree_mul (x y : G) : degree χ (x * y) = degree χ x + degree χ y := by
  rw [degree, map_mul, toAdd_mul]
  rfl

@[simp] theorem degree_inv (x : G) : degree χ x⁻¹ = -degree χ x := by
  rw [degree, map_inv, toAdd_inv]
  rfl

theorem degree_eq_zero {x : G} : degree χ x = 0 ↔ x ∈ χ.ker :=
  Multiplicative.toAdd.injective.eq_iff' (toAdd_one (α := ℤ))

/-- The last sentence of `thm:gen` concerns all pairs, without prescribing
their product. -/
def RealizesDegrees (m n : ℤ) : Prop :=
  ∃ x y : G, Subsemigroup.closure ({x, y} : Set G) = ⊤ ∧ degree χ x = m ∧ degree χ y = n

variable {χ} {m n : ℤ}

theorem RealizesDegrees.swap (h : RealizesDegrees χ m n) : RealizesDegrees χ n m := by
  obtain ⟨x, y, he, hx, hy⟩ := h
  exact ⟨y, x, by rw [Set.pair_comm, he], hy, hx⟩

/-- Subtracting the second degree from the first preserves positive generation.
The old first generator is a product of the new ones. -/
theorem RealizesDegrees.sub_left (h : RealizesDegrees χ m n) :
    RealizesDegrees χ (m - n) n := by
  obtain ⟨x, y, he, hx, hy⟩ := h
  refine ⟨x * y⁻¹, y, top_unique ?_, by rw [degree_mul, degree_inv, hx, hy, sub_eq_add_neg], hy⟩
  rw [← he, Subsemigroup.closure_le, Set.pair_subset_iff]
  let S := Subsemigroup.closure ({x * y⁻¹, y} : Set G)
  have hy' : y ∈ S := Subsemigroup.subset_closure (by simp)
  have hx' : x * y⁻¹ ∈ S := Subsemigroup.subset_closure (by simp)
  have hxS : x ∈ S := by simpa only [inv_mul_cancel_right] using mul_mem hx' hy'
  exact ⟨hxS, hy'⟩

theorem RealizesDegrees.sub_right (h : RealizesDegrees χ m n) :
    RealizesDegrees χ m (n - m) := h.swap.sub_left.swap

/-- Reverse the subtractive Euclidean algorithm in `thm:gen`. -/
theorem RealizesDegrees.of_coprime (h : RealizesDegrees χ (-1) 1) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    RealizesDegrees χ (-(a : ℤ)) b := by
  rcases Nat.lt_trichotomy a b with hlt | he | hgt
  · have h' := (h.of_coprime a (b - a) ha (by omega)
      ((Nat.coprime_sub_self_right hlt.le).mpr hc)).sub_right
    rwa [show ((b - a : ℕ) : ℤ) - -(a : ℤ) = b by omega] at h'
  · subst b
    have := (Nat.coprime_self a).mp hc
    subst a
    exact h
  · have h' := (h.of_coprime (a - b) b (by omega) hb
      ((Nat.coprime_sub_self_left hgt.le).mpr hc)).sub_left
    rwa [show -((a - b : ℕ) : ℤ) - b = -(a : ℤ) by omega] at h'
termination_by a + b

/-- Induction over nonempty positive words in the two generators. -/
theorem RealizesDegrees.induction (h : RealizesDegrees χ m n) (surj : Function.Surjective χ)
    (P : ℤ → Prop) (hm : P m) (hn : P n) (hadd : ∀ a b, P a → P b → P (a + b)) (z : ℤ) :
    P z := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := h
  obtain ⟨x, hx⟩ := surj (Multiplicative.ofAdd z)
  have he : z = degree χ x := by rw [degree, hx]; rfl
  rw [he]
  have hw : x ∈ Subsemigroup.closure ({a, b} : Set G) := hab ▸ Subsemigroup.mem_top x
  clear hx he
  induction hw using Subsemigroup.closure_induction with
  | mem y hy =>
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hm
    · obtain rfl := Set.mem_singleton_iff.mp hy
      exact hn
  | mul x y _ _ ihx ihy => rw [degree_mul]; exact hadd _ _ ihx ihy

/-- Necessity in `thm:gen` uses only surjectivity of χ, with no choice of an
initial generating pair. -/
theorem RealizesDegrees.necessary (h : RealizesDegrees χ m n) (surj : Function.Surjective χ) :
    m.natAbs.Coprime n.natAbs ∧ (m < 0 ∧ 0 < n ∨ n < 0 ∧ 0 < m) := by
  constructor
  · have hd := h.induction surj (fun z => (m.gcd n : ℤ) ∣ z)
      (Int.gcd_dvd_left m n) (Int.gcd_dvd_right m n) (fun _ _ => Int.dvd_add) 1
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd)
  · have neg : m < 0 ∨ n < 0 := by
      by_contra he
      have := h.induction surj (fun z => 0 ≤ z) (by omega) (by omega)
        (fun _ _ ha hb => by omega) (-1)
      omega
    have pos : 0 < m ∨ 0 < n := by
      by_contra he
      have := h.induction surj (fun z => z ≤ 0) (by omega) (by omega)
        (fun _ _ ha hb => by omega) 1
      omega
    omega

/-- The degree criterion of `thm:gen` from the starting pair in lines 1007–1008. -/
theorem realizesDegrees_iff (h : RealizesDegrees χ (-1) 1) (surj : Function.Surjective χ) :
    RealizesDegrees χ m n ↔
      m.natAbs.Coprime n.natAbs ∧ (m < 0 ∧ 0 < n ∨ n < 0 ∧ 0 < m) := by
  refine ⟨fun he => he.necessary surj, ?_⟩
  rintro ⟨hc, ⟨hm, hn⟩ | ⟨hn, hm⟩⟩
  · have e := h.of_coprime m.natAbs n.natAbs (by omega) (by omega) hc
    rwa [show -(m.natAbs : ℤ) = m by omega, show (n.natAbs : ℤ) = n by omega] at e
  · have e := (h.of_coprime n.natAbs m.natAbs (by omega) (by omega) hc.symm).swap
    rwa [show -(n.natAbs : ℤ) = n by omega, show (m.natAbs : ℤ) = m by omega] at e

/-- A positive semigroup containing the degree-zero subgroup and elements
of degrees −1 and 1 fills G, as used in `thm:gen` at line 1008. -/
theorem semigroup_top_of_degrees (S : Subsemigroup G) (hk : ∀ x ∈ χ.ker, x ∈ S)
    {a b : G} (ha : a ∈ S) (hb : b ∈ S) (da : degree χ a = -1) (db : degree χ b = 1) :
    S = ⊤ := by
  have rep (n : ℤ) : ∃ x ∈ S, degree χ x = n := by
    induction n using Int.induction_on with
    | zero => exact ⟨1, hk 1 χ.ker.one_mem, degree_one χ⟩
    | succ i ih =>
      obtain ⟨x, hx, dx⟩ := ih
      exact ⟨x * b, mul_mem hx hb, by rw [degree_mul, dx, db]⟩
    | pred i ih =>
      obtain ⟨x, hx, dx⟩ := ih
      exact ⟨x * a, mul_mem hx ha, by rw [degree_mul, dx, da, sub_eq_add_neg]⟩
  apply top_unique
  intro g _
  obtain ⟨x, hx, dx⟩ := rep (degree χ g)
  have he : g * x⁻¹ ∈ χ.ker := by
    rw [← degree_eq_zero, degree_mul, degree_inv, dx]; omega
  simpa only [inv_mul_cancel_right] using mul_mem (hk _ he) hx

/-- Construction of g₁ and g₂ in `thm:gen`, including both products. -/
theorem positive_pair_of_kernel {x Y Z : G} (dx : degree χ x = 1)
    (hz : Z = MulAut.conj x Y)
    (hN : Subsemigroup.closure ({Y, Z} : Set G) = χ.ker.toSubmonoid.toSubsemigroup) :
    ∃ a b : G, Subsemigroup.closure ({a, b} : Set G) = ⊤ ∧
      a * b = Y ∧ b * a = Z ∧ degree χ a = -1 ∧ degree χ b = 1 := by
  let S := Subsemigroup.closure ({x⁻¹, x * Y} : Set G)
  have ha : x⁻¹ ∈ S := Subsemigroup.subset_closure (by simp)
  have hb : x * Y ∈ S := Subsemigroup.subset_closure (by simp)
  have hY : x⁻¹ * (x * Y) = Y := inv_mul_cancel_left x Y
  have hZ : x * Y * x⁻¹ = Z := hz.symm
  have dY : degree χ Y = 0 := by
    rw [degree_eq_zero]
    change Y ∈ χ.ker.toSubmonoid.toSubsemigroup
    rw [← hN]
    exact Subsemigroup.subset_closure (by simp)
  have da : degree χ x⁻¹ = -1 := by rw [degree_inv, dx]
  have db : degree χ (x * Y) = 1 := by rw [degree_mul, dx, dY]; omega
  refine ⟨x⁻¹, x * Y, semigroup_top_of_degrees S ?_ ha hb da db, hY, hZ, da, db⟩
  change χ.ker.toSubmonoid.toSubsemigroup ≤ S
  rw [← hN, Subsemigroup.closure_le, Set.pair_subset_iff]
  exact ⟨hY ▸ mul_mem ha hb, hZ ▸ mul_mem hb ha⟩

end FreeCenter
