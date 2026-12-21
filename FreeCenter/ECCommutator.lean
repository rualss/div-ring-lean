module

public import FreeCenter.RationalFunction
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Commutators in centralizers and roots (`lem:ec`(a)). -/

@[expose] public section

namespace FreeCenter

universe u v

variable {V : Type u} [DivisionRing V] {k : Type*} [Field k] [Algebra k V]

/-- Extend V by a division ring W in which the specified division
subring E acts centrally. -/
theorem extend_over_central (E : Subfield V) (hk : ∀ a : k, algebraMap k V a ∈ E)
    {W : Type v} [DivisionRing W] (j : E →+* W)
    (hj : ∀ a b, j a * b = b * j a) :
    ∃ (L : Type (max u v)) (_ : DivisionRing L) (i : V →+* L) (l : W →+* L),
      CentralOver k i ∧ ∀ x : E, i x = l (j x) := by
  let f := E.subtype
  refine ⟨_, inferInstance, Amalgam.inLeft f j, Amalgam.inRight f j, ?_, Amalgam.agree f j⟩
  intro c z
  exact Amalgam.central f j ⟨_, hk c⟩ (Algebra.commutes c) (hj _) z

namespace Term

/-- Natural powers as terms in the language of rings. -/
def power {A ι : Type*} (x : Term A ι) : ℕ → Term A ι
  | 0 => 1
  | n+1 => power x n * x

@[simp] theorem eval_power {W ι : Type*} [DivisionRing W] (i : V →+* W)
    (x : ι → W) (p : Term V ι) (n : ℕ) :
    eval i x (power p n) = eval i x p ^ n := by
  induction n with
  | zero => rw [power, eval_one, pow_zero]
  | succ n ih => rw [power, eval_mul, ih, pow_succ]

end Term

open Term

/-- A root of every positive degree, already in the EC division ring.
The construction even allows b = 0. -/
theorem EC.root (h : EC k V) (b : V) {n : ℕ} (hn : 0 < n) :
    ∃ y : V, y ^ n = b := by
  let F := generated k ({b} : Set V)
  let _ := generatedField k (V := V) (X := {b}) (Set.pairwise_singleton _ _)
  let z : F := ⟨b, subset_generated k _ rfl⟩
  let f := algebraMap F (AlgebraicClosure F)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (f z) hn
  obtain ⟨W, _, i, j, hi, he⟩ := extend_over_central F (scalar_mem_generated k _) f
    (fun _ _ => mul_comm _ _)
  let S : System V Unit :=
    ⟨{(power (var ()) n, param b)}, ∅, Set.finite_singleton _, Set.finite_empty⟩
  have hs : S.Solved i (fun _ => j u) := by
    have hz : (j u) ^ n = i b := by rw [← map_pow, hu]; exact (he z).symm
    simpa [S, System.Solved] using hz
  obtain ⟨y, hy⟩ := h.transfer i hi _ _ hs
  exact ⟨y (), by simpa [S, System.Solved] using hy⟩

theorem EC.unit_root (h : EC k V) (b : Vˣ) {n : ℕ} (hn : 0 < n) :
    ∃ y : Vˣ, y ^ n = b := by
  obtain ⟨y, hy⟩ := h.root (b : V) hn
  have hn' : y ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne'] at hy
    exact b.ne_zero hy.symm
  exact ⟨Units.mk0 _ hn', Units.ext (by simpa using hy)⟩

/-- The extension of a field in which a given nonzero scalar is a
commutator, via the twist T ↦ bT of its rational function field. -/
theorem field_commutator_extension {F : Type u} [Field F] {b : F} (hb : b ≠ 0) :
    ∃ (W : Type u) (_ : DivisionRing W) (j : F →+* W) (u t : W),
      (∀ a w, j a * w = w * j a) ∧ u ≠ 0 ∧ t ≠ 0 ∧ u*t = j b * t * u := by
  let i := algebraMap F (RatFunc F)
  have ht : Transcendental F (i b * RatFunc.X) := by
    intro ha
    have h' := ha.smul b⁻¹
    rw [Algebra.smul_def, show algebraMap F (RatFunc F) = i from rfl, map_inv₀,
      inv_mul_cancel_left₀ ((map_ne_zero_iff i i.injective).mpr hb)] at h'
    exact RatFunc.transcendental_X h'
  obtain ⟨σ, hσ⟩ := rational_embedding ht
  have hg : (Grading.trivial (RatFunc F)).Preserves (Grading.trivial _) σ.toRingHom :=
    fun _ => (map_zero σ).symm
  obtain ⟨W, _, _, j, u, _, _, he, hc⟩ := Skew.implement σ.toRingHom _ hg
  refine ⟨W, inferInstance, j.comp i, u, j RatFunc.X,
    (fun c => hc (i c) (mul_comm _) (σ.commutes c)), u.ne_zero,
    (map_ne_zero_iff j j.injective).mpr RatFunc.X_ne_zero, ?_⟩
  have h := (ad_eq_iff _ _ _).mp (he RatFunc.X)
  change (u : W) * j RatFunc.X = j (σ RatFunc.X) * u at h
  rw [hσ, map_mul] at h
  exact h

/-- The simultaneous system ensures u and t both centralize x. -/
def commutatorSystem (x b : V) : System V Bool :=
  let u := var false
  let t := var true
  ⟨{(param x * u, u * param x), (param x * t, t * param x), (u*t, param b * t * u)},
    {(u, 0), (t, 0)}, by simp, by simp⟩

theorem commutator_solved {W : Type*} [DivisionRing W] (i : V →+* W) (x b : V)
    (v : Bool → W) : (commutatorSystem x b).Solved i v ↔
      (i x * v false = v false * i x ∧ i x * v true = v true * i x ∧
        v false * v true = i b * v true * v false) ∧ v false ≠ 0 ∧ v true ≠ 0 := by
  simp [commutatorSystem, System.Solved]

/-- `lem:ec`(a). Both entries of the commutator lie in C_V(x)ˣ.
Start with the commutative field k(x,b), without assuming b central in V. -/
theorem EC.centralizer_commutator (h : EC k V) (x : V)
    (b : Vˣ) (hb : (b : V) ∈ centralizer {x}) :
    ∃ u t : Vˣ, (u : V) ∈ centralizer {x} ∧ (t : V) ∈ centralizer {x} ∧
      u * t * u⁻¹ * t⁻¹ = b := by
  let X : Set V := {x, (b : V)}
  have hp : X.Pairwise Commute := by
    have hc : Commute x (b : V) := mem_centralizer.mp hb x rfl
    rintro a (rfl | ha) c (rfl | hc') _
    · exact Commute.refl _
    · obtain rfl := Set.mem_singleton_iff.mp hc'; exact hc
    · obtain rfl := Set.mem_singleton_iff.mp ha; exact hc.symm
    · obtain rfl := Set.mem_singleton_iff.mp ha
      obtain rfl := Set.mem_singleton_iff.mp hc'
      exact Commute.refl _
  let F := generated k X
  let _ := generatedField k hp
  let a : F := ⟨b, subset_generated k X (by simp [X])⟩
  let z : F := ⟨x, subset_generated k X (by simp [X])⟩
  have ha : a ≠ 0 := fun he => b.ne_zero (congrArg Subtype.val he)
  obtain ⟨L, _, j, u, t, hj, hu, ht, he⟩ := field_commutator_extension ha
  obtain ⟨W, _, i, l, hi, hl⟩ := extend_over_central F (scalar_mem_generated k _) j hj
  have hs : (commutatorSystem x b).Solved i (fun d => if d then l t else l u) := by
    rw [commutator_solved]
    have hx : i x = l (j z) := hl z
    have hb' : i b = l (j a) := hl a
    refine ⟨⟨?_, ?_, ?_⟩, (map_ne_zero_iff _ l.injective).mpr hu,
      (map_ne_zero_iff _ l.injective).mpr ht⟩
    · change i x * l u = l u * i x
      rw [hx, ← map_mul, hj, map_mul]
    · change i x * l t = l t * i x
      rw [hx, ← map_mul, hj, map_mul]
    · change l u * l t = i b * l t * l u
      rw [hb', ← map_mul, he, map_mul, map_mul]
  obtain ⟨v, hv⟩ := h.transfer _ hi _ _ hs
  rw [commutator_solved] at hv
  let p := Units.mk0 _ hv.2.1
  let q := Units.mk0 _ hv.2.2
  have he' : p * q = b * q * p := Units.ext hv.1.2.2
  refine ⟨p, q, mem_centralizer.mpr ?_, mem_centralizer.mpr ?_, ?_⟩
  · rintro _ rfl; exact hv.1.1
  · rintro _ rfl; exact hv.1.2.1
  · rw [he', mul_inv_cancel_right, mul_inv_cancel_right]

end FreeCenter
