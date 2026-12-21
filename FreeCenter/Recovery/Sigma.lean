module

public import FreeCenter.Recovery.Extensions

/-! The canonical lift of a transcendental unit in `lem:uce`.
The argument with commuting preimages also proves multiplicativity
on pairs that admit the indicated simultaneous conjugacy. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


def TransUnit (k : Type*) [Field k] [Algebra k V] (x : Vˣ) : Prop :=
  Transcendental k (x : V)

theorem TransUnit.pow {x : Vˣ} (h : TransUnit k x) {n : ℕ} (hn : 0 < n) :
    TransUnit k (x^n) := by
  rw [TransUnit,Units.val_pow_eq_pow_val]
  exact Transcendental.pow h hn

def innerAlg (k : Type*) [Field k] [Algebra k V] (u : Vˣ) : V →ₐ[k] V where
  toRingHom := (ad u).toRingHom
  commutes' a := (ad_eq_iff ..).mpr (Algebra.commutes a _).symm

theorem TransUnit.conj {x : Vˣ} (h : TransUnit k x) (g : Vˣ) :
    TransUnit k (MulAut.conj g x) :=
  (transcendental_map_iff (innerAlg k g)).mpr h

theorem EC.unit_conjugate (h : EC k V) {x y : Vˣ} (hx : TransUnit k x) (hy : TransUnit k y) :
    ∃ a : Vˣ, MulAut.conj a x = y := by
  obtain ⟨a,ha⟩ := h.transcendental_conjugate hx hy
  exact ⟨a,Units.ext ha⟩

theorem EC.commuting_factors (h : EC k V) {x y : Vˣ} (hc : Commute x y) :
    ∃ a b : Vˣ, Commute x a ∧ Commute x b ∧ ⁅a,b⁆ = y := by
  obtain ⟨a,b,ha,hb,he⟩ := h.centralizer_commutator x y
    (mem_centralizer.mpr (by rintro _ rfl; exact congrArg Units.val hc.eq))
  exact ⟨a,b,Units.ext (mem_centralizer.mp ha _ rfl),
    Units.ext (mem_centralizer.mp hb _ rfl),he⟩

variable {A : Type w} [Group A] {π : A →* Vˣ}

theorem EC.commute_above (h : EC k V) (hp : CentralExtension π)
    {x y : A} (hc : Commute (π x) (π y)) : Commute x y := by
  obtain ⟨a,b,ha,hb,he⟩ := h.commuting_factors hc
  obtain ⟨s,rfl⟩ := hp.onto a
  obtain ⟨t,rfl⟩ := hp.onto b
  rw [← commutatorElement_eq_one_iff_commute,
    CentralKernel.comm hp.central (rfl : π x = π x) (show π y = π ⁅s,t⁆ by
      rw [map_commutatorElement,he]),commutatorElement_eq_one_iff_commute]
  exact CentralKernel.comm_lift hp.central ha hb

theorem EC.comm_fixed (h : EC k V) (hp : CentralExtension π) {p q a b : A}
    (he : π a = π b)
    (hg : MulAut.conj (π p) (π a) = MulAut.conj (π q) (π a)) :
    ⁅p,a⁆ = ⁅q,b⁆ := by
  have hc : Commute (π (q⁻¹*p)) (π a) := by
    have hh := congrArg (MulAut.conj (π q)⁻¹) hg
    rw [← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul,inv_mul_cancel,
      map_one,MulAut.one_apply,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hh
    rw [map_mul,map_inv]
    exact hh
  have hh := (h.commute_above hp hc).eq
  have hf : MulAut.conj p a = MulAut.conj q a := by
    have hd := congrArg (fun z => q*z*p⁻¹) hh
    simp only [← mul_assoc,mul_inv_cancel_right,mul_inv_cancel] at hd
    simpa only [one_mul,MulAut.conj_apply] using hd
  rw [← CentralKernel.comm hp.central (rfl : π q = π q) he,commutatorElement_def,
    commutatorElement_def,← MulAut.conj_apply,← MulAut.conj_apply,hf]

/-- The properties of Σ. Values away from the transcendental
locus are immaterial. -/
structure SigmaLift (k : Type v) [Field k] [Algebra k V] (π : A →* Vˣ) where
  val : Vˣ → A
  lift : ∀ {x}, TransUnit k x → π (val x) = x
  comm : ∀ {x}, TransUnit k x → ∀ p a, π a = x → MulAut.conj (π p) x = x^2 →
    val x = ⁅p,a⁆

theorem EC.sigma_exists (h : EC k V) (hp : CentralExtension π) : Nonempty (SigmaLift k π) := by
  classical
  have hs (x : Vˣ) : ∃ t : A, TransUnit k x → π t = x ∧
      ∀ p a, π a = x → MulAut.conj (π p) x = x^2 → t = ⁅p,a⁆ := by
    by_cases hx : TransUnit k x
    · obtain ⟨g,hg⟩ := h.unit_conjugate hx (hx.pow (n := 2) (by decide))
      obtain ⟨s,rfl⟩ := hp.onto g
      obtain ⟨u,hu⟩ := hp.onto x
      refine ⟨⁅s,u⁆,fun _ => ⟨?_,fun p a ha he => h.comm_fixed hp (hu.trans ha.symm) ?_⟩⟩
      · rw [map_commutatorElement,hu,commutatorElement_def,← MulAut.conj_apply,hg,
          sq,mul_inv_cancel_right]
      · rw [hu,hg,he]
    exact ⟨1,fun h => (hx h).elim⟩
  choose t ht using hs
  exact ⟨⟨t,fun {_} hx => (ht _ hx).1,fun {_} hx => (ht _ hx).2⟩⟩


namespace SigmaLift

variable (s : SigmaLift k π)

theorem conjugate (h : EC k V) (hp : CentralExtension π) {x : Vˣ} (hx : TransUnit k x)
    (a : A) : s.val (MulAut.conj (π a) x) = MulAut.conj a (s.val x) := by
  obtain ⟨g,hg⟩ := h.unit_conjugate hx (hx.pow (n := 2) (by decide))
  obtain ⟨u,rfl⟩ := hp.onto g
  have he := s.comm hx u _ (s.lift hx) hg
  refine (s.comm (hx.conj (π a)) (MulAut.conj a u) (MulAut.conj a (s.val x)) ?_ ?_).trans ?_
  · simp only [MulAut.conj_apply,map_mul,map_inv,s.lift hx]
  · have hc : π (MulAut.conj a u) = MulAut.conj (π a) (π u) := by
      simp only [MulAut.conj_apply,map_mul,map_inv]
    rw [hc,← map_pow,← hg,← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul,
      MulAut.conj_apply (π a) (π u),inv_mul_cancel_right]
  · exact (map_commutatorElement (MulAut.conj a) u (s.val x)).symm.trans
      (congrArg (MulAut.conj a) he.symm)

theorem square (h : EC k V) (hp : CentralExtension π) {x : Vˣ} (hx : TransUnit k x) :
    s.val (x^2) = s.val x ^ 2 := by
  obtain ⟨g,hg⟩ := h.unit_conjugate hx (hx.pow (n := 2) (by decide))
  obtain ⟨u,rfl⟩ := hp.onto g
  have he := s.conjugate h hp hx u
  rw [hg] at he
  rw [he,conj_eq_commutatorElement_mul,← s.comm hx u _ (s.lift hx) hg,sq]

/-- It suffices to conjugate the two modified pairs directly. Their
products agree, so the lifted conjugator fixes the lifted product by
the commuting-preimages result. -/
theorem multiplicative (h : EC k V) (hp : CentralExtension π) {x y g : Vˣ}
    (hx : TransUnit k x) (hy : TransUnit k y)
    (hg : MulAut.conj g (x^2) = x) (he : MulAut.conj g y = x*y) :
    s.val (x*y) = s.val x * s.val y := by
  obtain ⟨u,rfl⟩ := hp.onto g
  have hc : Commute (π u) (π (s.val (x^2) * s.val y)) := by
    rw [map_mul,s.lift (hx.pow (by decide)),s.lift hy]
    have hh : MulAut.conj (π u) (x^2*y) = x^2*y := by
      rw [map_mul,hg,he,sq,mul_assoc]
    rwa [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hh
  have h₀ : MulAut.conj u (s.val (x^2) * s.val y) = s.val (x^2) * s.val y :=
    (h.commute_above hp hc).mul_inv_cancel
  rw [map_mul,← s.conjugate h hp (hx.pow (by decide)),← s.conjugate h hp hy,hg,he,
    s.square h hp hx,sq,mul_assoc] at h₀
  exact mul_left_cancel h₀

end SigmaLift

end
end FreeCenter
