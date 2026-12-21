module

public import FreeCenter.Quotients.Derived

/-! The correction is a character with values in the scalar
quotient. Perfectness eliminates any projective centralizer error
on N. See `thm:B`, lines 1726–1730. -/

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

def reference (W : Subgroup Lˣ) [W.Normal] (ψ : Orientation M.D L) :
    M.Hm m →* Lˣ ⧸ W :=
  (QuotientGroup.mk' W).comp ((Orientation.theta ψ).toMonoidHom.comp (M.Hm m).subtype)

def errorTerm (ψ : Orientation M.D L) (x : M.Hm m) :=
  (M.reference m W ψ x)⁻¹ * M.raw m e x

variable {M m e} {ψ : Orientation M.D L}

theorem Agrees.centralizes (h : M.Agrees m e ψ) (x : M.Hm m) (a : M.N) :
    Commute (M.errorTerm m e ψ x) (QuotientGroup.mk' W (Orientation.theta ψ a.val)) := by
  let f := M.reference m W ψ
  let p := M.raw m e
  have he (b : M.N) : p (M.includeN m b) = f (M.includeN m b) := h b
  have hc : MulAut.conj (p x) (f (M.includeN m a)) =
      MulAut.conj (f x) (f (M.includeN m a)) := by
    have hh := he (restrictConj M.N x.val a)
    have ht : M.includeN m (restrictConj M.N x.val a) = MulAut.conj x (M.includeN m a) := rfl
    rw [ht,MulAut.conj_apply,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,he] at hh
    exact hh
  have hh := congrArg (MulAut.conj (f x)⁻¹) hc
  rw [← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul,inv_mul_cancel,
    map_one,MulAut.one_apply,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hh
  exact hh

theorem Agrees.scalar (h : M.Agrees m e ψ) (hw : W ≤ Subgroup.center Lˣ) (x : M.Hm m) :
    M.errorTerm m e ψ x ∈ (scalarsIn W).range := by
  obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective W (M.errorTerm m e ψ x)
  rw [← hy]
  apply (ambient_mem _ _ hw _).mpr
  let θ := Orientation.theta ψ
  have hp := M.perfect
  have hc (a : M.N) : Commute y (θ a.val) :=
    CentralKernel.centralizer_lift (quotient_central W hw).central
      (f := θ.toMonoidHom.comp M.N.subtype) (fun b => by rw [hy]; exact h.centralizes x b) a
  obtain ⟨b,rfl⟩ := θ.surjective y
  rw [center_equiv,← M.centralizer_N,Subgroup.mem_centralizer_iff]
  intro a ha
  apply θ.injective
  rw [map_mul,map_mul]
  exact (hc ⟨a,ha⟩).symm.eq

theorem Agrees.central_error (h : M.Agrees m e ψ) (hw : W ≤ Subgroup.center Lˣ)
    (x : M.Hm m) : M.errorTerm m e ψ x ∈ Subgroup.center (Lˣ ⧸ W) := by
  obtain ⟨a,ha⟩ := h.scalar hw x
  exact ha ▸ scalar_center W a

theorem Agrees.twist (h : M.Agrees m e ψ) (hw : W ≤ Subgroup.center Lˣ) :
    ∃ ω : line m →* Factors.scalar W, ∀ x : M.Hm m,
      M.raw m e x = M.reference m W ψ x * scalarsIn W (ω (M.degreeMap m x)) := by
  choose t ht using fun x => MonoidHom.mem_range.mp (h.scalar hw x)
  have he : ∀ x, M.raw m e x = M.reference m W ψ x * scalarsIn W (t x) :=
    fun x => by rw [ht,errorTerm,mul_inv_cancel_left]
  let d : M.Hm m →* Factors.scalar W :=
    { toFun := t
      map_one' := by
        apply ambient_inj
        change scalarsIn W _ = _
        rw [ht,errorTerm,map_one,map_one,inv_one,one_mul,map_one]
      map_mul' := by
        intro x y
        apply ambient_inj
        change scalarsIn W (t (x*y)) = scalarsIn W (t x * t y)
        rw [map_mul,ht,ht,ht,errorTerm,map_mul,map_mul,mul_inv_rev]
        rw [mul_assoc,← mul_assoc (M.reference m W ψ x)⁻¹]
        change _ * (M.errorTerm m e ψ x * _) = _
        rw [← mul_assoc,Subgroup.mem_center_iff.mp (h.central_error hw x),mul_assoc]
        rfl }
  have hk : (M.degreeMap m).ker ≤ d.ker := by
    rw [M.degreeMap_ker]
    rintro _ ⟨x,rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply ambient_inj
    change scalarsIn W (t _) = _
    rw [ht,errorTerm,h x,map_one]
    exact inv_mul_cancel _
  obtain ⟨ω,hω⟩ := factor _ (M.degreeMap_surj m) d hk
  exact ⟨ω,fun x => by rw [← MonoidHom.comp_apply ω (M.degreeMap m),hω]; exact he _⟩


theorem center_in_image (ψ : Orientation M.D L) (m) :
    Subgroup.center Lˣ ≤ (M.Hm m).map (Orientation.theta ψ).toMonoidHom := by
  intro y hy
  obtain ⟨x,rfl⟩ := (Orientation.theta ψ).surjective y
  exact ⟨x,M.center_le m ((center_equiv _ _).mp hy),rfl⟩

theorem Agrees.image (h : M.Agrees m e ψ) (hw : W ≤ Subgroup.center Lˣ)
    (hj : W ≤ J) : (M.Hm m).map (Orientation.theta ψ).toMonoidHom = J := by
  let θ := (Orientation.theta ψ).toMonoidHom
  have he : M.projected m e hw = (project L).comp (θ.comp (M.Hm m).subtype) := by
    obtain ⟨ω,hω⟩ := h.twist hw
    apply MonoidHom.ext
    intro x
    have hc : forget W hw (scalarsIn W (ω (M.degreeMap m x))) = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [ker_forget]
      exact ⟨_,rfl⟩
    rw [projected,MonoidHom.comp_apply,hω,map_mul,hc,mul_one]
    rfl
  have hh := M.projected_range m e hw
  rw [he,MonoidHom.range_comp,MonoidHom.range_comp,Subgroup.range_subtype] at hh
  have ha : (project L).ker ≤ (M.Hm m).map θ := by
    rw [project,QuotientGroup.ker_mk']
    exact center_in_image ψ m
  have hb : (project L).ker ≤ J := by
    rw [project,QuotientGroup.ker_mk']
    exact h.target_center hj
  exact (Subgroup.comap_map_eq_self ha).symm.trans
    ((congrArg (Subgroup.comap (project L)) hh).trans (Subgroup.comap_map_eq_self hb))


variable (M m) (W : Subgroup Lˣ) [W.Normal]

def translated (ρ : Orientation M.D L) (ω : line m →* Factors.scalar W) :
    M.Hm m →* Lˣ ⧸ W where
  toFun x := M.reference m W ρ x * scalarsIn W (ω (M.degreeMap m x))
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul]
    rw [mul_assoc,mul_assoc,← mul_assoc (M.reference m W ρ y),
      Subgroup.mem_center_iff.mp (scalar_center W (ω (M.degreeMap m x))) (M.reference m W ρ y),mul_assoc]

theorem translated_N (ρ : Orientation M.D L) (ω : line m →* Factors.scalar W) (x : M.N) :
    M.translated m W ρ ω (M.includeN m x) = QuotientGroup.mk' W (Orientation.theta ρ x.val) := by
  change M.reference m W ρ _ * scalarsIn W (ω _) = _
  rw [degreeMap_N,map_one,map_one,mul_one]
  rfl

theorem translated_central (ρ : Orientation M.D L) (ω : line m →* Factors.scalar W) (x : M.Hm m)
    (hx : x.val ∈ Subgroup.center M.Dˣ) :
    M.translated m W ρ ω x = QuotientGroup.mk' W (Orientation.theta ρ x.val) :=
  M.translated_N m W ρ ω ⟨x.val,M.main.scalars (M.unit_center.le hx)⟩

omit [Z.Normal] in
theorem translated_one (ρ : Orientation M.D L) (ω : line m →* Factors.scalar W)
    (hw : W ≤ Subgroup.center Lˣ) (hz : Z.map (Orientation.theta ρ).toMonoidHom = W)
    (x : M.Hm m) (he : M.translated m W ρ ω x = 1) : x.val ∈ Z := by
  change M.reference m W ρ x * scalarsIn W (ω (M.degreeMap m x)) = 1 at he
  have hc : Orientation.theta ρ x.val ∈ Subgroup.center Lˣ := by
    apply (ambient_mem _ _ hw _).mp
    exact ⟨(ω (M.degreeMap m x))⁻¹,(map_inv _ _).trans (eq_inv_of_mul_eq_one_left he).symm⟩
  have hk : M.translated m W ρ ω x = 1 := he
  rw [M.translated_central m W ρ ω x ((center_equiv _ _).mp hc)] at hk
  have hh : Orientation.theta ρ x.val ∈ W := (QuotientGroup.eq_one_iff _).mp hk
  rw [← hz] at hh
  obtain ⟨y,hy,hy'⟩ := hh
  exact (Orientation.theta ρ).injective hy' ▸ hy

theorem translated_onto (ρ : Orientation M.D L) (ω : line m →* Factors.scalar W)
    (hJ : (M.Hm m).map (Orientation.theta ρ).toMonoidHom = J) (a : J) :
    ∃ x, M.translated m W ρ ω x = ambient J W (cls J W a) := by
  obtain ⟨g,hg,hg'⟩ := hJ.ge a.prop
  let x : M.Hm m := ⟨g,hg⟩
  let d := ω (M.degreeMap m x)
  obtain ⟨b,hb⟩ := cls_surj _ _ d⁻¹
  obtain ⟨y,hy⟩ := (Orientation.theta ρ).surjective b.val
  have hc : y ∈ Subgroup.center M.Dˣ := (center_equiv _ _).mp (hy.symm ▸ b.prop)
  let z : M.Hm m := ⟨y,M.center_le m hc⟩
  have he : M.translated m W ρ ω z = (scalarsIn W d)⁻¹ := by
    rw [M.translated_central m W ρ ω z hc,← map_inv,← hb]
    exact congrArg (QuotientGroup.mk' W) hy
  refine ⟨x*z,?_⟩
  rw [map_mul,he]
  change M.reference m W ρ x * scalarsIn W d * _ = _
  rw [mul_inv_cancel_right]
  exact congrArg (QuotientGroup.mk' W) hg'

end Model
end
end FreeCenter
