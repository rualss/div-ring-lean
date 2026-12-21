module

public import FreeCenter.GradedEC

/-! The finite-system argument in `lem:conj`, lines 346–347, also for
graded extensions. The existence of the initial extension is separate. -/

@[expose] public section

namespace FreeCenter

variable {V W P k : Type*} [DivisionRing V] [DivisionRing W] [DivisionRing P] [Field k]
  [Algebra k V] [Algebra k P]

open Term

/-- Simultaneous conjugation of prescribed pairs, with a nonzero variable. -/
def conjSystem (X : Set (V × V)) (hX : X.Finite) : System V Unit where
  eqs := (fun p : V × V => (var () * param p.1, param p.2 * var ())) '' X
  neqs := {(var (), 0)}
  finite_eqs := hX.image _
  finite_neqs := Set.finite_singleton _

theorem conjSystem_solved (X : Set (V × V)) (hX : X.Finite) (i : V →+* W) (x : Unit → W) :
    (conjSystem X hX).Solved i x ↔
      (∀ p ∈ X, x () * i p.1 = i p.2 * x ()) ∧ x () ≠ 0 := by
  simp [conjSystem, System.Solved]

/-- Every finite list of conjugation requirements descends by EC. -/
theorem EC.conj_pairs (h : EC k V) (i : V →+* W) (hi : CentralOver k i)
    (X : Set (V × V)) (hX : X.Finite) (u : Wˣ)
    (hu : ∀ p ∈ X, ad u (i p.1) = i p.2) : ∃ v : Vˣ, ∀ p ∈ X, ad v p.1 = p.2 := by
  have he : (conjSystem X hX).Solved i (fun _ => u) :=
    (conjSystem_solved X hX i _).mpr ⟨fun p hp => (ad_eq_iff _ _ _).mp (hu p hp), u.ne_zero⟩
  obtain ⟨y, hy⟩ := h.transfer i hi _ _ he
  rw [conjSystem_solved] at hy
  exact ⟨Units.mk0 _ hy.2, fun p hp => (ad_eq_iff _ _ _).mpr (hy.1 p hp)⟩

/-- The graded variant requires an even witness and permits any parities
of the given coefficients. -/
theorem GradedEC.conj_pairs {G : Grading V} {H : Grading W} (h : GradedEC k G)
    (i : V →+* W) (hi : CentralOver k i) (hg : G.Preserves H i)
    (X : Set (V × V)) (hX : X.Finite) (u : Wˣ) (hu₀ : H.Even u)
    (hu : ∀ p ∈ X, ad u (i p.1) = i p.2) :
    ∃ v : Vˣ, G.Even v ∧ ∀ p ∈ X, ad v p.1 = p.2 := by
  have he : (conjSystem X hX).Solved i (fun _ => u) :=
    (conjSystem_solved X hX i _).mpr ⟨fun p hp => (ad_eq_iff _ _ _).mp (hu p hp), u.ne_zero⟩
  have hp : H.Matches (fun _ : Unit => some false) (fun _ => u) := by
    intro _ b hb
    cases hb
    exact hu₀
  obtain ⟨y, hy, hy'⟩ := h.transfer i hi hg _ _ _ he hp
  rw [conjSystem_solved] at hy
  exact ⟨Units.mk0 _ hy.2, hy' () false rfl, fun p hp => (ad_eq_iff _ _ _).mpr (hy.1 p hp)⟩

/-- Conjugation on generators gives conjugation on the entire division
ring, including every rational expression over k. -/
theorem conj_eq_of_generated {X : Set P} (ht : generated k X = ⊤)
    (f g : P →+* V) (hf : ∀ a : k, f (algebraMap k P a) = algebraMap k V a)
    (hg : ∀ a : k, g (algebraMap k P a) = algebraMap k V a)
    (v : Vˣ) (hv : ∀ p ∈ X, ad v (f p) = g p) :
    ∀ p, ad v (f p) = g p := by
  have he : (ad v).toRingHom.comp f = g := by
    apply RingHom.eq_of_eqOn_of_field_closure_eq_top (show Subfield.closure _ = ⊤ from ht)
    rintro p (⟨a, rfl⟩ | hp)
    · change ad v (f _) = g _
      rw [hf, hg, ad_eq_iff]
      exact (Algebra.commutes a _).symm
    · exact hv p hp
  exact DFunLike.congr_fun he

/-- Descent in `lem:conj`. The two homomorphisms are the inclusion of P₁
and the given isomorphism followed by the inclusion of P₂. -/
theorem EC.conjugate_fg (h : EC k V) (i : V →+* W) (hi : CentralOver k i)
    {X : Set P} (hX : X.Finite) (ht : generated k X = ⊤)
    (f g : P →+* V) (hf : ∀ a : k, f (algebraMap k P a) = algebraMap k V a)
    (hg : ∀ a : k, g (algebraMap k P a) = algebraMap k V a)
    (u : Wˣ) (hu : ∀ p, ad u (i (f p)) = i (g p)) :
    ∃ v : Vˣ, ∀ p, ad v (f p) = g p := by
  obtain ⟨v, hv⟩ := h.conj_pairs i hi _ (hX.image (fun p => (f p, g p))) u
    (by rintro _ ⟨p, _, rfl⟩; exact hu p)
  exact ⟨v, conj_eq_of_generated ht f g hf hg v fun p hp => hv _ ⟨p, hp, rfl⟩⟩

/-- Graded descent in `lem:conj` with an even conjugator. -/
theorem GradedEC.conjugate_fg {G : Grading V} {H : Grading W} (h : GradedEC k G)
    (i : V →+* W) (hi : CentralOver k i) (he : G.Preserves H i)
    {X : Set P} (hX : X.Finite) (ht : generated k X = ⊤)
    (f g : P →+* V) (hf : ∀ a : k, f (algebraMap k P a) = algebraMap k V a)
    (hg : ∀ a : k, g (algebraMap k P a) = algebraMap k V a)
    (u : Wˣ) (hu₀ : H.Even u) (hu : ∀ p, ad u (i (f p)) = i (g p)) :
    ∃ v : Vˣ, G.Even v ∧ ∀ p, ad v (f p) = g p := by
  obtain ⟨v, hv₀, hv⟩ := h.conj_pairs i hi he _ (hX.image (fun p => (f p, g p))) u hu₀
    (by rintro _ ⟨p, _, rfl⟩; exact hu p)
  exact ⟨v, hv₀, conj_eq_of_generated ht f g hf hg v fun p hp => hv _ ⟨p, hp, rfl⟩⟩

end FreeCenter
