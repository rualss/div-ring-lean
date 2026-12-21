module

public import FreeCenter.Density.Correction

/-! The mutual commutators of two generating conjugacy classes in
a perfect group generate it as a subgroup. See Step 3 of `thm:dense`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {G : Type*} [Group G]


def ClassGenerates (x : G) : Prop :=
  ∀ K : Subgroup G, (∀ a, MulAut.conj a x ∈ K) → K = ⊤

theorem ClassGenerates.central {g : G} (h : ClassGenerates g)
    {A : Type*} [Group A] (f : G →* A) (y : A)
    (hy : ∀ a, Commute (f (MulAut.conj a g)) y) (x : G) : Commute (f x) y := by
  let K := Subgroup.centralizer ({y} : Set A)
  have he := h (K.comap f) (fun a => Subgroup.mem_centralizer_singleton_iff.mpr (hy a))
  have hm : x ∈ K.comap f := he.symm ▸ Subgroup.mem_top x
  exact Subgroup.mem_centralizer_singleton_iff.mp hm

theorem ClassGenerates.mutual [Group.IsPerfect G] {g h : G}
    (hg : ClassGenerates g) (hh : ClassGenerates h) (K : Subgroup G)
    (hk : ∀ a b, ⁅MulAut.conj a g,MulAut.conj b h⁆ ∈ K) : K = ⊤ := by
  let f := QuotientGroup.mk' K.normalCore
  have he (a b) : Commute (f (MulAut.conj a g)) (f (MulAut.conj b h)) := by
    rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff _).mpr
    intro u
    change MulAut.conj u _ ∈ K
    rw [map_commutatorElement,← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul]
    exact hk _ _
  have hc : commutator G ≤ f.ker := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact hg.central f _ (fun a => (hh.central f _ (fun b => (he a b).symm) y).symm) x
  rw [Group.IsPerfect.commutator_eq_top] at hc
  exact top_unique (hc.trans ((QuotientGroup.ker_mk' _).le.trans K.normalCore_le))

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)

open Plane

theorem class_generates (h : T.Rich) {g : T.H} (hg : ¬Scalar g.val.val) : ClassGenerates g := by
  intro K hk
  apply top_unique
  intro a _
  have he : T.H ≤ K.map T.H.subtype := by
    refine (T.all_transvections h).ge.trans ((Subgroup.closure_le _).mpr ?_)
    intro x hx
    obtain ⟨p,q,r,s,rfl⟩ := T.four_transvections h hg hx
    have hm (p q : T.H) : two g p q ∈ K :=
      mul_mem (hk p) (by rw [map_inv]; exact inv_mem (hk q))
    exact ⟨four g p q r s,mul_mem (hm ..) (hm ..),map_four T.H.subtype _ _ _ _ _⟩
  obtain ⟨y,hy,hy'⟩ := he a.prop
  exact (T.H.subtype_injective (show T.H.subtype y = T.H.subtype a from hy')) ▸ hy

theorem mutual_centralizer (h : T.Rich) {g f : T.H} (hg : ¬Scalar g.val.val)
    (hf : ¬Scalar f.val.val) {a : T.MatUnits}
    (hc : ∀ p q : T.N,
      Commute a ((⁅MulAut.conj (T.toH p) g,MulAut.conj (T.toH q) f⁆ : T.H) : T.MatUnits))
    (x : T.H) : Commute a (x : T.MatUnits) := by
  let F (z : T.H × T.H) : T.MatUnits := (⁅MulAut.conj z.1 g,MulAut.conj z.2 f⁆ : T.H)
  have hF : Continuous F := by
    unfold F
    simp only [commutatorElement_def,MulAut.conj_apply]
    fun_prop
  let K := (Subgroup.centralizer ({a} : Set T.MatUnits)).comap T.H.subtype
  have := T.perfect_H h
  have he : K = ⊤ := by
    apply (T.class_generates h hg).mutual (T.class_generates h hf)
    intro p q
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact ((T.dense_N h).induction_on₂ (p := fun b c => Commute a (F (b,c)))
      (isClosed_eq (continuous_const.mul hF) (hF.mul continuous_const)) hc p q).symm
  exact (Subgroup.mem_centralizer_singleton_iff.mp
    (show x ∈ K from he.symm ▸ Subgroup.mem_top _)).symm

end Twins
end
end FreeCenter
