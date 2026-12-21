module

public import FreeCenter.Recovery.Section

/-! Pullback of arbitrary central extensions. Universality of the
scalar quotient and the lift on each EC piece in `lem:uce` and
`aux:lifts`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


namespace CentralExtension

variable {G H A : Type*} [Group G] [Group H] [Group A] (f : G →* H) {q : A →* H}

def pull (f : G →* H) (q : A →* H) : Subgroup (G × A) where
  carrier := {p | f p.1 = q p.2}
  one_mem' := (map_one f).trans (map_one q).symm
  mul_mem' := fun {_ _} hx hy => (map_mul f _ _).trans
    ((congrArg₂ (· * ·) hx hy).trans (map_mul q _ _).symm)
  inv_mem' := fun {_} hx => (map_inv f _).trans ((congrArg Inv.inv hx).trans (map_inv q _).symm)

def first (f : G →* H) (q : A →* H) := (MonoidHom.fst G A).comp (pull f q).subtype
def second (f : G →* H) (q : A →* H) := (MonoidHom.snd G A).comp (pull f q).subtype

theorem pullback (hq : CentralExtension q) : CentralExtension (first f q) := by
  constructor
  · intro x
    obtain ⟨a,ha⟩ := hq.onto (f x)
    exact ⟨⟨(x,a),ha.symm⟩,rfl⟩
  intro x hx
  have he : x.val.1 = 1 := hx
  have hc : x.val.2 ∈ Subgroup.center A := hq.central
    (MonoidHom.mem_ker.mpr (x.prop.symm.trans ((congrArg f he).trans (map_one f))))
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Subtype.ext
  exact Prod.ext (show y.val.1*x.val.1 = x.val.1*y.val.1 by rw [he,mul_one,one_mul])
    (Subgroup.mem_center_iff.mp hc _)

end CentralExtension

open CentralExtension

theorem EC.unique_lift (h : EC k V) {t : Vˣ} (ht : TransUnit k t) {G H : Type*}
    [Group G] [Group H] (f : Vˣ →* H) {q : G →* H} (hq : CentralExtension q) :
    ∃! g : Vˣ →* G, q.comp g = f := by
  obtain ⟨s,hs,_⟩ := h.unique_section ht (hq.pullback f)
  let g := (second f q).comp s
  have hg : q.comp g = f := MonoidHom.ext fun x => (s x).prop.symm.trans
    (congrArg f (show (s x).val.1 = x from DFunLike.congr_fun hs _))
  have := h.perfect
  exact ⟨g,hg,fun g' hg' => CentralKernel.lift_unique hq.central
    (fun x => DFunLike.congr_fun (hg'.trans hg.symm) x)⟩

theorem EC.universal (h : EC k V) {t : Vˣ} (ht : TransUnit k t) :
    UniversalCentral.{w} (project V) :=
  ⟨project_central V,fun _ hq => h.unique_lift ht _ hq⟩

theorem EC.uce (h : EC k V) {x : V} (hx : Transcendental k x) :
    (∀ {G : Type w} [Group G] (π : G →* Vˣ), CentralExtension π →
      ∃! s : Vˣ →* G, π.comp s = MonoidHom.id Vˣ) ∧ UniversalCentral.{w} (project V) := by
  have ht : TransUnit k (Units.mk0 x hx.ne_zero) := hx
  exact ⟨fun _ hp => h.unique_section ht hp,h.universal ht⟩

theorem EC.projective_lift (h : EC k V) {t : Vˣ} (ht : TransUnit k t)
    {L : Type w} [DivisionRing L] (f : Vˣ →* ProjectiveUnits L) :
    ∃! g : Vˣ →* Lˣ, (project L).comp g = f :=
  h.unique_lift ht f (project_central L)

end
end FreeCenter
