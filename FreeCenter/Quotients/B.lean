module

public import FreeCenter.Quotients.Twist

/-! Theorem B. Two-sided characterization for arbitrary maps, and
uniqueness of both pieces of the description. Scalar classes are
multiplied in Lˣ/Z_L via the faithful maps from both subquotients.
See `thm:B`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open Multiplicative

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C]



namespace Model

variable (M : Model.{u} k C) (m : ℕ)

open Factors

variable {L : Type w} [DivisionRing L] {J W : Subgroup Lˣ} {Z : Subgroup M.Dˣ}
    [Z.Normal] [W.Normal] (e : Factors.Quot (M.Hm m) Z ≃* Factors.Quot J W)
    (hZ : Z ≤ Scalars k M.D) (hW : W ≤ Subgroup.center Lˣ) (hj : W ≤ J)
    (ha : AlmostSubnormal J)

abbrev Parameters (W : Subgroup Lˣ) [W.Normal] :=
  Orientation M.D L × (line m →* Factors.scalar W)

def Describes (Ψ : Factors.Quot (M.Hm m) Z → Factors.Quot J W)
    (p : M.Parameters m W) : Prop :=
  Z.map (Orientation.theta p.1).toMonoidHom = W ∧
  (M.Hm m).map (Orientation.theta p.1).toMonoidHom = J ∧
  ∀ x : M.Hm m, ambient J W (Ψ (cls (M.Hm m) Z x)) =
    QuotientGroup.mk' W (Orientation.theta p.1 x.val) * scalarsIn W (p.2 (M.degreeMap m x))

include hZ hW hj ha in
theorem description : ∃ p, M.Describes m (Z := Z) (J := J) (W := W) e p := by
  obtain ⟨ψ,hψ⟩ := M.agree_exists m e hZ hW ha
  obtain ⟨ω,hω⟩ := hψ.twist hW
  exact ⟨(ψ,ω),hψ.scalars hZ hW,hψ.image hW hj,hω⟩

namespace Describes
variable {M m} {Ψ : Factors.Quot (M.Hm m) Z → Factors.Quot J W} {p q : M.Parameters m W}

theorem apply (h : M.Describes m Ψ p) (x : M.Hm m) :
    ambient J W (Ψ (cls _ Z x)) = M.translated m W p.1 p.2 x := h.2.2 x

theorem hom (h : M.Describes m Ψ p) :
    ∃ f : Factors.Quot (M.Hm m) Z →* Factors.Quot J W, ⇑f = Ψ := by
  have he : Ψ 1 = 1 := by
    apply ambient_inj
    rw [← map_one (cls (M.Hm m) Z),h.apply,map_one,map_one]
  have hm (x y) : Ψ (x*y) = Ψ x * Ψ y := by
    obtain ⟨a,rfl⟩ := cls_surj _ _ x
    obtain ⟨b,rfl⟩ := cls_surj _ _ y
    apply ambient_inj
    rw [← map_mul,h.apply,map_mul,map_mul,h.apply,h.apply]
  exact ⟨⟨⟨Ψ,he⟩,hm⟩,rfl⟩

theorem iso (h : M.Describes m Ψ p) (hw : W ≤ Subgroup.center Lˣ) :
    ∃ e : Factors.Quot (M.Hm m) Z ≃* Factors.Quot J W, ⇑e = Ψ := by
  obtain ⟨f,rfl⟩ := h.hom
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := cls_surj _ _ x
    apply (cls_one _ _ a).mpr
    apply M.translated_one m W p.1 p.2 hw h.1
    rw [← h.apply,hx,map_one]
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨a,rfl⟩ := cls_surj _ _ y
    obtain ⟨x,hx⟩ := M.translated_onto m W p.1 p.2 h.2.1 a
    exact ⟨cls _ _ x,ambient_inj J W ((h.apply x).trans hx)⟩
  exact ⟨MulEquiv.ofBijective f ⟨hi,hs⟩,rfl⟩

theorem unique (h : M.Describes m Ψ p) (h' : M.Describes m Ψ q)
    (hw : W ≤ Subgroup.center Lˣ) : p = q := by
  obtain ⟨e,rfl⟩ := h.iso hw
  have ha {r : M.Parameters m W} (he : M.Describes m e r) : M.Agrees m e r.1 :=
    fun a => (he.apply _).trans (M.translated_N _ _ _ _ a)
  have he := M.agree_unique m e (ha h) (ha h') hw
  apply Prod.ext he
  apply MonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := M.degreeMap_surj m z
  have hh := (h.2.2 x).symm.trans (h'.2.2 x)
  rw [he] at hh
  exact ambient_inj _ W (mul_left_cancel hh)

end Describes

include hZ hW hj ha in
theorem characterize (Ψ : Factors.Quot (M.Hm m) Z → Factors.Quot J W) :
    ((∃ e : Factors.Quot (M.Hm m) Z ≃* Factors.Quot J W, ⇑e = Ψ) ↔
      ∃ p, M.Describes m Ψ p) ∧
    ∀ p q, M.Describes m Ψ p → M.Describes m Ψ q → p = q := by
  refine ⟨⟨?_,fun ⟨_,h⟩ => h.iso hW⟩,fun _ _ h h' => h.unique h' hW⟩
  rintro ⟨e,rfl⟩
  exact M.description m e hZ hW hj ha

/-- Only the two stated scalar inclusions and almost subnormality
of J are assumed. Normality of the denominators follows from them.
The domain of ω is the integer subgroup mℤ, including the trivial
group when m = 0. -/
theorem theorem_B {L : Type w} [DivisionRing L] (Z : Subgroup M.Dˣ) (J W : Subgroup Lˣ)
    (hz : Z ≤ Scalars k M.D) (hJ : AlmostSubnormal J) (hw : W ≤ Subgroup.center Lˣ ⊓ J) :
    let _ := Subgroup.normal_of_le_center (hz.trans M.unit_center.ge)
    let _ := Subgroup.normal_of_le_center (hw.trans inf_le_left)
    ∀ Ψ : Factors.Quot (M.Hm m) Z → Factors.Quot J W,
      ((∃ e : Factors.Quot (M.Hm m) Z ≃* Factors.Quot J W, ⇑e = Ψ) ↔
        ∃ p, M.Describes m Ψ p) ∧
      ∀ p q, M.Describes m Ψ p → M.Describes m Ψ q → p = q := by
  let _ := Subgroup.normal_of_le_center (hz.trans M.unit_center.ge)
  let _ := Subgroup.normal_of_le_center (hw.trans inf_le_left)
  exact M.characterize m hz (hw.trans inf_le_left) (hw.trans inf_le_right) hJ

end Model
end
end FreeCenter
