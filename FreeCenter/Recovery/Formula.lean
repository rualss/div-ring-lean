module

public import FreeCenter.Recovery.Generators
public import FreeCenter.Recovery.Mobius
public import FreeCenter.Recovery.Common

/-! The fractional-linear formula of `prop:mobius`. Conjugation
transports one equality on the transcendental class. A common
commutator then transfers the same function between components. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


variable {L : Type w} [DivisionRing L]

/-- Equation (mob) with one scalar for the entire component. -/
def MobiusLaw (m : Mobius k) (φ : Vˣ →* Lˣ) : Prop :=
  ∃ c ∈ Subgroup.center Lˣ, ∀ x : Vˣ, TransUnit k x →
    ∃ y : Vˣ, (y : V) = m.eval (x : V) ∧ 1 + (φ x : L) = ↑(c*φ y)

/-- Convert a projective equality at one point into (mob). -/
theorem EC.mobius_at (h : EC k V) {m : Mobius k} {φ : Vˣ →* Lˣ}
    {x y : Vˣ} (hx : TransUnit k x) (hy : (y : V) = m.eval (x : V))
    {w : Lˣ} (hw : (w : L) = 1 + φ x) (he : project L (φ y) = project L w) :
    MobiusLaw m φ := by
  let c := w * (φ y)⁻¹
  have hc : c ∈ Subgroup.center Lˣ := (project_central L).central <|
    MonoidHom.mem_ker.mpr (by unfold c; rw [map_mul,map_inv,he,mul_inv_cancel])
  have hh : 1 + (φ x : L) = ↑(c*φ y) := by unfold c; rw [inv_mul_cancel_right,hw]
  refine ⟨c,hc,fun a ha => ?_⟩
  obtain ⟨g,rfl⟩ := h.unit_conjugate hx ha
  have hg (b) : φ (MulAut.conj g b) = MulAut.conj (φ g) (φ b) := by
    simp only [MulAut.conj_apply,map_mul,map_inv]
  refine ⟨MulAut.conj g y,?_,?_⟩
  · have := m.eval_map (innerAlg k g) (x : V)
    rw [← hy] at this
    exact this
  · have hc' : MulAut.conj (φ g) c = c :=
      (show Commute (φ g) c from Subgroup.mem_center_iff.mp hc _).mul_inv_cancel
    have := congrArg (ad (φ g)) hh
    rw [map_add,map_one,ad_unit,ad_unit,map_mul,hc'] at this
    rwa [hg,hg]

namespace Recovery

variable {D G : Type*} [DivisionRing D] [Algebra k D] [Group G]
    {W : Type*} [DivisionRing W] [Algebra k W]

def Common {i : G →* Dˣ} (P : Component k V i) (Q : Component k W i) : Prop :=
  ∃ (a b : Vˣ) (a' b' : Wˣ), P.j a = Q.j a' ∧ P.j b = Q.j b' ∧ TransUnit k ⁅a,b⁆

namespace Setting

variable (S : Setting k D G L) (P : Component k V S.inc) (Q : Component k W S.inc)

theorem mobius (hd : P.Determines) : ∃ m : Mobius k, MobiusLaw m (S.lift P) := by
  obtain ⟨x,hx⟩ := P.trans
  obtain ⟨y,w,hw,he,ha,hb⟩ := S.same_field P hd hx
  obtain ⟨m,hm⟩ := Mobius.generator hx ha hb
  exact ⟨m,P.ec.mobius_at hx hm.symm hw ((S.project_lift P y).trans he)⟩

theorem overlap {x : Vˣ} {z : Wˣ} (he : P.j x = Q.j z) : P.i x = Q.i z :=
  congrArg Units.val ((P.units x).symm.trans ((congrArg S.inc he).trans (Q.units z)))

theorem transport (hc : Common P Q) {m : Mobius k} (h : MobiusLaw m (S.lift P)) :
    MobiusLaw m (S.lift Q) := by
  obtain ⟨a,b,c,d,ha,hb,hx⟩ := hc
  have he : P.j ⁅a,b⁆ = Q.j ⁅c,d⁆ := by rw [map_commutatorElement,map_commutatorElement,ha,hb]
  have hi := S.overlap P Q he
  have ht : TransUnit k ⁅c,d⁆ := (transcendental_map_iff Q.i).mp
    (hi ▸ (transcendental_map_iff P.i).mpr hx)
  have he' : S.lift P ⁅a,b⁆ = S.lift Q ⁅c,d⁆ := by
    rw [map_commutatorElement,map_commutatorElement]
    exact CentralKernel.comm (project_central L).central
      (by rw [project_lift,project_lift,ha]) (by rw [project_lift,project_lift,hb])
  obtain ⟨l,hl,hf⟩ := h
  obtain ⟨y,hy,hw⟩ := hf _ hx
  let z := Units.mk0 _ (m.eval_ne (show Transcendental k (↑⁅c,d⁆ : W) from ht))
  have hz : P.j y = Q.j z := by
    apply S.faithful
    rw [P.units,Q.units]
    apply Units.ext
    rw [umap_val,umap_val,hy,m.eval_map,hi,← m.eval_map]
    rfl
  refine Q.ec.mobius_at ht (y := z) rfl (w := l*S.lift P y) ?_ ?_
  · rw [← hw,he']
  · have hl' : project L l = 1 := (QuotientGroup.eq_one_iff _).mpr hl
    rw [map_mul,hl',one_mul,project_lift,project_lift,hz]

end Setting
end Recovery
end
end FreeCenter
