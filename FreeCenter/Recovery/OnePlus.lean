module

public import FreeCenter.Recovery.Universal
public import FreeCenter.Initial.Tower

/-! The subnormal chain argument in `lem:oneplus`. At each step,
choose a preceding transcendental unit commuting with the current
conjugator. This avoids any bound on the length of the chain. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


open Diagram Term

theorem EC.commuting_trans (h : EC k V) {t : Vˣ} (ht : TransUnit k t) (u : Vˣ) :
    ∃ x : Vˣ, TransUnit k x ∧ Commute u x := by
  obtain ⟨W,_,_,i,z,_,_,hi,_,hc,_⟩ := Skew.adjoin_central (AlgEquiv.refl : V ≃ₐ[k] V)
  let a (_ _ : Unit) : Expr V := param t.val
  let b (_ _ : Unit) : Expr V := var ()
  let e : Expr V × Expr V := (var () * param u.val,param u.val * var ())
  have hp (_ : Unit) : Possible k (plug i.toRingHom z ∘ a ()) (plug i.toRingHom z ∘ b ()) :=
    Diagram.single ((transcendental_map_iff i).mpr ht) (IndependentPowers.transcendental (i := i) hi) _
  obtain ⟨x,hx,hx'⟩ := h.auxiliary i z.ne_zero a b {e} (Set.finite_singleton _)
    (by rintro _ rfl; exact hc _) hp
  obtain ⟨v,hv⟩ := hx' ()
  have he : MulAut.conj v t = x := Units.ext (hv ())
  exact ⟨x,he ▸ ht.conj v,Units.ext (hx e rfl).symm⟩

namespace Recovery

variable {L : Type w} [DivisionRing L] (φ : Vˣ →* Lˣ)

open Classical in
def less (x : Vˣ) : Lˣ :=
  if h : 1 - (φ x : L) ≠ 0 then Units.mk0 _ h else 1

variable {φ}

theorem less_val {x : Vˣ} (hx : φ x ≠ 1) : (less φ x : L) = 1 - (φ x : L) := by
  have hh : 1 - (φ x : L) ≠ 0 := sub_ne_zero.mpr (fun he => hx (Units.ext he.symm))
  rw [less,dite_eq_left hh,Units.val_mk0]

theorem less_conj {x y : Vˣ} (hx : φ x ≠ 1) (hy : φ y ≠ 1) {u : Vˣ}
    (hu : MulAut.conj u x = y) : MulAut.conj (φ u) (less φ x) = less φ y := by
  have he : MulAut.conj (φ u) (φ x) = φ y := by
    rw [← hu,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]
  apply Units.ext
  rw [← ad_unit,less_val hx,less_val hy,map_sub,map_one,ad_unit,he]

theorem ratio_comm {x y z u : Vˣ} (hx : φ x ≠ 1) (hy : φ y ≠ 1) (hz : φ z ≠ 1)
    (hu : MulAut.conj u x = y) (hc : Commute u z) :
    ⁅φ u,less φ x*(less φ z)⁻¹⁆ = less φ y * (less φ x)⁻¹ := by
  have he : MulAut.conj (φ u) (less φ z) = less φ z := less_conj hz hz hc.mul_inv_cancel
  rw [commutatorElement_def,← MulAut.conj_apply,map_mul,map_inv,less_conj hx hy hu,he,
    mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]

theorem ratio (h : EC k V) (hn : ∀ x, TransUnit k x → φ x ≠ 1)
    {H : Subgroup Lˣ} (hs : H.IsSubnormal) (hi : ∀ u, φ u ∈ H) {x y : Vˣ}
    (hx : TransUnit k x) (hy : TransUnit k y) :
    less φ y * (less φ x)⁻¹ ∈ H := by
  induction hs generalizing x y with
  | top => exact Subgroup.mem_top _
  | step H K hl _ hh ih =>
    obtain ⟨u,hu⟩ := h.unit_conjugate hx hy
    obtain ⟨z,hz,hc⟩ := h.commuting_trans hx u
    have hm := ih (fun v => hl (hi v)) hz hx
    let a : K := ⟨φ u,hl (hi u)⟩
    let b : K := ⟨_,hm⟩
    have he : ⁅a,b⁆ ∈ H.subgroupOf K :=
      Subgroup.commutator_le_left (H.subgroupOf K) ⊤
        (Subgroup.commutator_mem_commutator (show a ∈ H.subgroupOf K from hi u) (Subgroup.mem_top _))
    rw [← ratio_comm (hn _ hx) (hn _ hy) (hn _ hz) hu hc]
    exact he

theorem oneplus (h : EC k V) (hn : ∀ x, TransUnit k x → φ x ≠ 1)
    {H : Subgroup Lˣ} (hs : H.IsSubnormal) (hi : ∀ u, φ u ∈ H)
    {x : Vˣ} (hx : TransUnit k x) :
    ∃ a ∈ H, (a : L) = 1 + φ x := by
  have hy := hx.pow (n := 2) (by decide)
  refine ⟨_,ratio h hn hs hi hx hy,?_⟩
  rw [Units.val_mul,Units.val_inv_eq_inv_val,
    mul_inv_eq_iff_eq_mul₀ (less φ x).ne_zero,less_val (hn _ hx),less_val (hn _ hy),
    map_pow,Units.val_pow_eq_pow_val,add_mul,one_mul,mul_sub,mul_one,sq]
  abel

end Recovery
end
end FreeCenter
