module

public import FreeCenter.Tree.Paths

/-! A group acting freely on a tree without inversions is free,
`base:free-tree`. Lift invariant edge differences to a free group
and integrate on the tree. The resulting homomorphism is injective,
so Nielsen–Schreier applies. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Tree

open SimpleGraph

variable {V G K : Type*} [Group G] [Group K] {X : SimpleGraph V}


variable [MulAction G V]

def FreeOn (G V : Type*) [Group G] [MulAction G V] : Prop :=
  ∀ (g : G) (x : V), g • x = x → g = 1

def NoInversions (G : Type*) [Group G] [MulAction G V] (X : SimpleGraph V) : Prop :=
  ∀ (g : G) (x y : V), X.Adj x y → g • x = y → g • y ≠ x

theorem coordinates (hf : FreeOn G V) :
    ∃ c : V → G, ∀ (g : G) x, c (g • x) = g*c x := by
  let π := Quotient.mk (MulAction.orbitRel G V)
  have he (x : V) : ∃ g : G, g • (π x).out = x :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact (π x).out_eq.symm))
  choose c hc using he
  refine ⟨c,fun g x => ?_⟩
  have hp : π (g • x) = π x := Quotient.sound (MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩))
  have hv := hc (g • x)
  rw [hp] at hv
  apply inv_mul_eq_one.mp
  apply hf _ (π x).out
  rw [mul_smul,mul_smul,hc]
  conv_lhs => rhs; rw [← hv]
  rw [inv_smul_smul]

theorem labels (hi : NoInversions G X) (c : V → G) (hc : ∀ (g : G) x, c (g • x) = g*c x) :
    ∃ L : V → V → FreeGroup G,
      (∀ x y, X.Adj x y → L y x = (L x y)⁻¹) ∧
      (∀ (g : G) x y, L (g • x) (g • y) = L x y) ∧
      ∀ x y, FreeGroup.lift id (L x y) = (c x)⁻¹ * c y := by
  classical
  let rel := MulAction.orbitRel G (V × V)
  let π (x y : V) := Quotient.mk rel (x,y)
  let _ := linearOrderOfSTO (@WellOrderingRel (Quotient rel))
  let p (x y : V) := FreeGroup.of ((c x)⁻¹*c y)
  let L (x y : V) := if π x y < π y x then p x y else (p y x)⁻¹
  have hs (g : G) (x y : V) : π (g • x) (g • y) = π x y :=
    Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩))
  refine ⟨L,?_,?_,?_⟩
  · intro x y he
    have hn : π x y ≠ π y x := by
      intro h
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
        (Quotient.exact h.symm))
      exact hi g x y he (congrArg Prod.fst hg) (congrArg Prod.snd hg)
    rcases hn.lt_or_gt with h | h
    · simp [L,h,h.not_gt]
    simp [L,h,h.not_gt]
  · intro g x y
    simp only [L,hs,p,hc,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  · intro x y
    unfold L
    split <;> simp [p]

theorem free_action (h : X.IsTree)
    (ha : ∀ (g : G) x y, X.Adj x y → X.Adj (g • x) (g • y))
    (hf : FreeOn G V) (hi : NoInversions G X) : IsFreeGroup G := by
  obtain ⟨c,hc⟩ := coordinates hf
  obtain ⟨L,hL,hg,he⟩ := labels hi c hc
  obtain ⟨t,ht⟩ := integrate h L hL
  let r := Classical.choice h.connected.nonempty
  have hs (g : G) (x y : V) (hxy : X.Adj x y) :
      t (g • y) = t (g • x) * L x y := by rw [ht _ _ (ha _ _ _ hxy),hg]
  have hu (g : G) (a b : V) : t (g • a) * (t a)⁻¹ = t (g • b) * (t b)⁻¹ :=
    compare h.connected (t := fun x => t (g • x)) L (hs g) ht a b
  let f : G →* FreeGroup G :=
    { toFun g := t (g • r) * (t r)⁻¹
      map_one' := by rw [one_smul,mul_inv_cancel]
      map_mul' := by
        intro a b
        rw [mul_smul,hu a r (b • r),mul_assoc,inv_mul_cancel_left] }
  have hv (x y : V) (ha : X.Adj x y) :
      FreeGroup.lift id (t y) = FreeGroup.lift id (t x) * ((c x)⁻¹ * c y) := by
    rw [ht x y ha,map_mul,he]
  have hw (a b : V) := compare h.connected (t := fun x => FreeGroup.lift id (t x))
    (s := c) (fun x y => (c x)⁻¹ * c y) hv (fun _ _ _ => (mul_inv_cancel_left ..).symm) a b
  have hinj : Function.Injective f := by
    intro a b heb
    have ht' : t (a • r) = t (b • r) := mul_right_cancel heb
    have he' := hw (a • r) (b • r)
    rw [ht',hc,hc] at he'
    exact mul_right_cancel (inv_injective (mul_left_cancel he'))
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hinj).symm

end Tree
end
end FreeCenter
