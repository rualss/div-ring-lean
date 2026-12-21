module

public import FreeCenter.Recovery.Sources

/-! The double centralizer argument of `prop:mobius`. A preimage
of 1+φ(x) generates exactly the same field as x, first by the
ambient double centralizer and then by EC in the component. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Recovery

open scoped commutatorElement

variable {k D G V L : Type*} [Field k] [DivisionRing D] [Algebra k D] [Group G]
    [DivisionRing V] [Algebra k V] [DivisionRing L]


def Component.Determines {ι : G →* Dˣ} (P : Component k V ι) : Prop :=
  ∀ (x : Vˣ) (z : Dˣ), (∀ a : Vˣ, Commute x a → Commute z (umap P.i a)) →
    ∃ y : Vˣ, (y : V) ∈ generated k ({(x : V)} : Set V) ∧ umap P.i y = z

theorem internal_double (h : EC k V) (x z : Vˣ)
    (hc : ∀ a : Vˣ, Commute x a → Commute z a) :
    (z : V) ∈ generated k ({(x : V)} : Set V) := by
  rw [← h.double_centralizer _ (Set.finite_singleton _)]
  apply mem_centralizer.mpr
  intro a ha
  by_cases hn : a = 0
  · rw [hn,mul_zero,zero_mul]
  exact congrArg Units.val (hc (Units.mk0 a hn) (Units.ext (mem_centralizer.mp ha _ rfl))).symm.eq

theorem self_determines (h : EC k V) {t : Vˣ} (ht : TransUnit k t) :
    (h.component ht).Determines := by
  intro x z hc
  refine ⟨z,internal_double h _ _ ?_,Units.ext rfl⟩
  intro a ha
  have he : umap (h.component ht).i a = a := Units.ext rfl
  exact he ▸ hc a ha

theorem model_determines {C : Type*} [DivisionRing C] [Algebra k C] (M : Model.{u} k C) :
    M.componentE.Determines := by
  intro x z hc
  have he : (z : M.D) ∈ generated k (M.fields.inE '' ({(x : M.E)} : Set M.E)) := by
    rw [← M.L.double_image _ (Set.finite_singleton _)]
    apply mem_centralizer.mpr
    intro b hb
    obtain ⟨⟨a,rfl⟩,ha⟩ := hb
    by_cases hn : a = 0
    · simp [hn]
    have hi : Commute x (Units.mk0 a hn) := by
      apply Units.ext
      apply M.fields.inE.toRingHom.injective
      rw [Units.val_mul,Units.val_mul,map_mul,map_mul]
      exact mem_centralizer.mp ha _ ⟨_,rfl,rfl⟩
    exact congrArg Units.val (hc _ hi).symm.eq
  rw [← generated_image M.fields.inE] at he
  obtain ⟨a,ha,he⟩ := he
  have hn : a ≠ 0 := fun h => z.ne_zero (he.symm.trans (h ▸ map_zero _))
  exact ⟨Units.mk0 _ hn,ha,Units.ext he⟩

namespace Setting

variable (S : Setting k D G L) (P : Component k V S.inc)

theorem centralizer_transfer {p : G} {x : Vˣ}
    (h : ∀ a : Vˣ, Commute x a → Commute (S.Φ p) (S.Φ (P.j a)))
    (a : Vˣ) (ha : Commute x a) : Commute p (P.j a) := by
  obtain ⟨b,c,hb,hc,he⟩ := P.ec.commuting_factors ha
  exact S.centralizer (h _ hb) (h _ hc) (by rw [← map_commutatorElement,he])

theorem centralizer_forward {x : Vˣ} {w : Lˣ} {p : G}
    (hw : (w : L) = 1 + S.lift P x) (hp : S.Φ p = project L w) (a : Vˣ)
    (ha : Commute x a) : Commute (S.inc p) (umap P.i a) := by
  rw [← P.units]
  apply Commute.map
  apply S.centralizer_transfer P _ _ ha
  intro b hb
  rw [hp,← S.project_lift]
  apply Commute.map
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,hw,add_mul,mul_add,one_mul,mul_one]
  exact congrArg ((S.lift P b : L) + ·) (congrArg Units.val (hb.map (S.lift P)).eq)

theorem centralizer_back {x y : Vˣ} {w : Lˣ}
    (hw : (w : L) = 1 + S.lift P x) (hp : S.Φ (P.j y) = project L w)
    (a : Vˣ) (ha : Commute y a) : Commute x a := by
  have he (b : Vˣ) (hb : Commute y b) : Commute (S.Φ (P.j x)) (S.Φ (P.j b)) := by
    rw [← S.project_lift,← S.project_lift]
    apply Commute.map
    have hc : Commute w (S.lift P b) := by
      have hh := CentralKernel.conjugation (project_central L).central
        ((S.project_lift P y).trans hp)
      have := (hb.map (S.lift P)).mul_inv_cancel
      change MulAut.conj (S.lift P y) (S.lift P b) = S.lift P b at this
      rwa [hh,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at this
    have hc' := congrArg Units.val hc.eq
    rw [Units.val_mul,Units.val_mul,hw,add_mul,mul_add,one_mul,mul_one] at hc'
    exact Units.ext (add_left_cancel hc')
  have hh := (S.centralizer_transfer P he a ha).map S.inc
  rw [P.units,P.units] at hh
  exact umap_injective P.i (by rw [map_mul,map_mul]; exact hh.eq)

theorem same_field (hd : P.Determines) {x : Vˣ} (hx : TransUnit k x) :
    ∃ (y : Vˣ) (w : Lˣ), (w : L) = 1 + S.lift P x ∧ S.Φ (P.j y) = project L w ∧
       (y : V) ∈ generated k ({(x : V)} : Set V) ∧ (x : V) ∈ generated k ({(y : V)} : Set V) := by
  obtain ⟨w,⟨p,hp⟩,hw⟩ := S.oneplus P hx
  obtain ⟨y,hy,he⟩ := hd x _ (S.centralizer_forward P hw hp)
  have he' : P.j y = p := S.faithful ((P.units y).trans he)
  subst p
  exact ⟨y,w,hw,hp,hy,internal_double P.ec _ _ (S.centralizer_back P hw hp)⟩

end Setting
end Recovery
end
end FreeCenter
