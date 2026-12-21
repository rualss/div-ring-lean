module

public import FreeCenter.Series.Matrix
public import Mathlib.Topology.Algebra.Nonarchimedean.Bases
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Group.Pointwise

/-! The t-adic topology of `aux:embedding`. Subgroups of series
vanishing below each integer give the full neighborhood basis. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Filter Topology

namespace Series

def filtration (n : ℤ) : AddSubgroup T.Series where
  carrier := {x | AtLeast n x}
  add_mem' := fun hx hy => AtLeast.add hx hy
  zero_mem' := .zero _ _
  neg_mem' := fun hx => AtLeast.neg hx

theorem basis : RingSubgroupsBasis (filtration T) where
  inter i j := ⟨max i j,fun _ h =>
    ⟨AtLeast.mono h (le_max_left ..),AtLeast.mono h (le_max_right ..)⟩⟩
  mul := by
    intro i
    refine ⟨max i 0,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (AtLeast.mul hx hy).mono (by omega)
  leftMul := by
    intro x i
    exact ⟨i-ord x,fun _ h => ((ord_bound x).mul h).mono (by omega)⟩
  rightMul := by
    intro x i
    exact ⟨i-ord x,fun _ h => (AtLeast.mul h (ord_bound x)).mono (by omega)⟩

instance : TopologicalSpace T.Series := (basis T).topology
instance : IsTopologicalRing T.Series := (basis T).toRingFilterBasis.isTopologicalRing

variable {T} {m n : ℤ} {x y : T.Series}

theorem neighborhoods (x : T.Series) :
    (𝓝 x).HasBasis (fun _ => True) (fun n : ℤ => {y | AtLeast n (y-x)}) :=
  (basis T).hasBasis_nhds x

theorem near (x : T.Series) (m : ℤ) : ∀ᶠ y in 𝓝 x, AtLeast m (y-x) :=
  (neighborhoods x).mem_of_mem (i := m) trivial

theorem converges {ι : Type*} {l : Filter ι} {f : ι → T.Series} :
    Tendsto f l (𝓝 x) ↔ ∀ m : ℤ, ∀ᶠ i in l, AtLeast m (f i-x) := by
  constructor
  · intro h m
    exact h.eventually (near x m)
  · intro h s hs
    obtain ⟨m,_,hm⟩ := (neighborhoods x).mem_iff.mp hs
    exact (h m).mono (fun i hi => hm hi)

theorem agree (hx : x ≠ 0) (h : AtLeast (ord x + 1) (y-x)) :
    y ≠ 0 ∧ ord y = ord x := by
  have he : coeff T y (ord x) = coeff T x (ord x) :=
    sub_eq_zero.mp ((coeff_sub y x _).symm.trans (h _ (by omega)))
  have hb : AtLeast (ord x) y := by
    have := (h.mono (show ord x ≤ ord x+1 by omega)).add (ord_bound x)
    rwa [sub_add_cancel] at this
  have hn := he.symm ▸ leading_ne hx
  exact ⟨fun e => hn (e ▸ coeff_zero ..),hb.eq_ord hn⟩

theorem locally (hx : x ≠ 0) : ∀ᶠ y in 𝓝 x, y ≠ 0 ∧ ord y = ord x :=
  (near _ _).mono (fun _ => agree hx)

theorem ord_inv (hx : x ≠ 0) : ord x⁻¹ = -ord x := by
  have h := ord_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx,ord_one] at h
  omega

instance (T : Twins.{u} k) : T2Space T.Series := by
  rw [IsTopologicalAddGroup.t2Space_iff_zero_closed,← isOpen_compl_iff,isOpen_iff_mem_nhds]
  exact fun _ hx => (locally hx).mono (fun _ h => h.1)

instance (T : Twins.{u} k) : IsTopologicalDivisionRing T.Series where
  continuousAt_inv₀ := by
    intro x hx
    apply converges.mpr
    intro m
    filter_upwards [locally hx,near x (m + ord x + ord x)] with y hy h
    rw [inv_sub_inv' hy.1 hx,← neg_sub y x]
    apply (((ord_bound _).mul h.neg).mul (ord_bound _)).mono
    rw [ord_inv hy.1,ord_inv hx,hy.2]
    omega

end Series
end Twins
end
end FreeCenter
