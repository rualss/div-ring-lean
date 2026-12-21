module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-! Integration of noncommutative edge labels on an arbitrary tree,
for the free action theorem of `base:free-tree`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Tree

open SimpleGraph

variable {V G K : Type*} [Group G] [Group K] {X : SimpleGraph V}


def value (L : V → V → K) : {x y : V} → X.Walk x y → K
  | _,_,.nil => 1
  | x,_,.cons (v := z) _ p => value L p * L z x

theorem constant_on_walk {U : Type*} (f : V → U) (hf : ∀ a b, X.Adj a b → f a = f b)
    {x y} (p : X.Walk x y) : f x = f y := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hf _ _ h).trans ih

theorem constant_on_connected {U : Type*} (h : X.Connected) (f : V → U)
    (hf : ∀ a b, X.Adj a b → f a = f b) (x y) : f x = f y :=
  constant_on_walk f hf (h x y).some

theorem integrate (h : X.IsTree) (L : V → V → K)
    (hi : ∀ x y, X.Adj x y → L y x = (L x y)⁻¹) :
    ∃ t : V → K, ∀ x y, X.Adj x y → t y = t x * L x y := by
  let r := Classical.choice h.connected.nonempty
  choose p hp using fun x => h.connected.exists_walk_length_eq_dist x r
  let t (x : V) := value L (p x)
  have he (x y) (ha : X.Adj x y) (hd : X.dist r y = X.dist r x + 1) :
      t y = t x * L x y := by
    have hu : p y = Walk.cons ha.symm (p x) := by
      apply (h.existsUnique_path y r).unique ((p y).isPath_of_length_eq_dist (hp y))
      apply Walk.isPath_of_length_eq_dist
      rw [Walk.length_cons,hp,dist_comm (u := x),dist_comm (u := y),hd]
    unfold t
    rw [hu]
    rfl
  refine ⟨t,fun x y ha => ?_⟩
  rcases h.dist_eq_dist_add_one_of_adj r ha with hd | hd
  · rw [he y x ha.symm hd,hi _ _ ha,inv_mul_cancel_right]
  exact he x y ha hd

theorem compare (h : X.Connected) {t s : V → K} (L : V → V → K)
    (ht : ∀ x y, X.Adj x y → t y = t x * L x y)
    (hs : ∀ x y, X.Adj x y → s y = s x * L x y) (a b : V) :
    t a * (s a)⁻¹ = t b * (s b)⁻¹ := by
  refine constant_on_connected h (fun x => t x * (s x)⁻¹) ?_ a b
  intro x y he
  rw [ht x y he,hs x y he,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

end Tree
end
end FreeCenter
