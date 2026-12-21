module

public import FreeCenter.ECSimple
public import FreeCenter.Projective

/-! Central kernels and uniqueness of lifts from perfect groups.
Used for `lem:uce`, `aux:lifts`, `prop:mobius` and `thm:B`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {G : Type*} [Group G]


variable {H A : Type*} [Group H] [Group A]

/-- Every central extension is a surjection with central kernel.
The group upstairs may live in a different universe. -/
structure CentralExtension (π : G →* H) : Prop where
  onto : Function.Surjective π
  central : π.ker ≤ Subgroup.center G

theorem project_central (V : Type*) [DivisionRing V] : CentralExtension (project V) :=
  ⟨QuotientGroup.mk'_surjective _,by rw [project,QuotientGroup.ker_mk']⟩

namespace CentralKernel

variable {π : G →* H} (h : π.ker ≤ Subgroup.center G)
include h

theorem conjugation {a b : G} (he : π a = π b) : MulAut.conj a = MulAut.conj b := by
  have ha := h (show a*b⁻¹ ∈ π.ker by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel])
  have ht : MulAut.conj (a*b⁻¹) = 1 := by
    ext1 x
    rw [MulAut.conj_apply,← Subgroup.mem_center_iff.mp ha x,mul_inv_cancel_right]
    rfl
  rwa [map_mul,map_inv,mul_inv_eq_one] at ht

theorem comm_left {a b : G} (he : π a = π b) (x : G) : ⁅a,x⁆ = ⁅b,x⁆ := by
  rw [commutatorElement_def,commutatorElement_def,← MulAut.conj_apply,
    ← MulAut.conj_apply,conjugation h he]

theorem comm {a b x y : G} (he : π a = π b) (hx : π x = π y) : ⁅a,x⁆ = ⁅b,y⁆ := by
  rw [comm_left h he,← commutatorElement_inv,comm_left h hx,commutatorElement_inv]

/-- Whenever an element is a commutator of two elements commuting
modulo the kernel with z, it commutes with z upstairs. -/
theorem comm_lift {z a b : G} (ha : Commute (π z) (π a)) (hb : Commute (π z) (π b)) :
    Commute z ⁅a,b⁆ := by
  have he (x : G) (hx : Commute (π z) (π x)) : π (MulAut.conj z x) = π x := by
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,hx.eq,mul_inv_cancel_right]
  have hh : MulAut.conj z ⁅a,b⁆ = ⁅a,b⁆ := by
    rw [map_commutatorElement,comm h (he a ha) (he b hb)]
  rwa [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hh

theorem lift_unique [Group.IsPerfect A] {f g : A →* G} (he : ∀ a, π (f a) = π (g a)) :
    f = g := by
  have ht : commutator A ≤ f.eqLocus g := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change f ⁅x,y⁆ = g ⁅x,y⁆
    rw [map_commutatorElement,map_commutatorElement,comm h (he _) (he _)]
  rw [Group.IsPerfect.commutator_eq_top] at ht
  exact MonoidHom.ext fun x => ht (Subgroup.mem_top x)

theorem centralizer_lift [Group.IsPerfect A] {f : A →* G} {x : G}
    (hc : ∀ a, Commute (π x) (π (f a))) (a : A) : Commute x (f a) := by
  have hh : (MulAut.conj x).toMonoidHom.comp f = f := by
    apply lift_unique h
    intro b
    change π (MulAut.conj x (f b)) = _
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,(hc b).eq,mul_inv_cancel_right]
  have he : MulAut.conj x (f a) = f a := DFunLike.congr_fun hh _
  rwa [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at he

end CentralKernel

/-- Universal property with respect to central extensions of the
base group. -/
def UniversalCentral {G H : Type*} [Group G] [Group H] (π : G →* H) : Prop :=
  CentralExtension π ∧ ∀ {A : Type u} [Group A] (q : A →* H), CentralExtension q →
    ∃! f : G →* A, q.comp f = π

end
end FreeCenter
