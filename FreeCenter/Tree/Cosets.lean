module

public import FreeCenter.Tree.Free
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The bipartite graph with vertex sets G/A, G/B and edges
between the cosets with a common representative. Used in
`base:free-tree` and `thm:units`(c). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace CosetTree

open SimpleGraph

variable {G : Type u} [Group G] (A B : Subgroup G)


abbrev Vertex := (G ⧸ A) ⊕ (G ⧸ B)

def left (g : G) : Vertex A B := .inl (QuotientGroup.mk g)
def right (g : G) : Vertex A B := .inr (QuotientGroup.mk g)

def graph : SimpleGraph (Vertex A B) where
  Adj x y := ∃ g, (x = left A B g ∧ y = right A B g) ∨ (x = right A B g ∧ y = left A B g)
  symm := by
    constructor
    rintro x y ⟨g,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨g,.inr ⟨rfl,rfl⟩⟩
    exact ⟨g,.inl ⟨rfl,rfl⟩⟩
  loopless := by
    constructor
    rintro x ⟨g,⟨rfl,h⟩|⟨rfl,h⟩⟩ <;> cases h

theorem edge (g : G) : (graph A B).Adj (left A B g) (right A B g) := ⟨g,.inl ⟨rfl,rfl⟩⟩

theorem vertex (x : Vertex A B) : ∃ g, x = left A B g ∨ x = right A B g := by
  rcases x with x | x
  · obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨g,Or.inl rfl⟩
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨g,Or.inr rfl⟩

theorem left_mul (x : G) {a} (ha : a ∈ A) : left A B (x*a) = left A B x :=
  congrArg Sum.inl (QuotientGroup.eq.mpr (by
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    exact inv_mem ha))

theorem right_mul (x : G) {a} (ha : a ∈ B) : right A B (x*a) = right A B x :=
  congrArg Sum.inr (QuotientGroup.eq.mpr (by
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    exact inv_mem ha))

def Generate := ∀ K : Subgroup G, A ≤ K → B ≤ K → K = ⊤

variable {A B}

theorem connected (h : Generate A B) : (graph A B).Connected := by
  let f (x : G) := (graph A B).Reachable (left A B 1) (left A B x)
  have he (x : G) : f x ↔ (graph A B).Reachable (left A B 1) (right A B x) :=
    ⟨fun h => h.trans (edge _ _ _).reachable,fun h => h.trans (edge _ _ _).reachable.symm⟩
  let K : Subgroup G :=
    { carrier := {g | ∀ x, f (x*g) ↔ f x}
      one_mem' := fun x => by rw [mul_one]
      mul_mem' := fun {a b} ha hb x => by rw [← mul_assoc,hb,ha]
      inv_mem' := fun {a} ha x => by simpa only [inv_mul_cancel_right] using (ha (x*a⁻¹)).symm }
  have hk : K = ⊤ := by
    apply h
    · intro a ha x
      unfold f
      rw [left_mul _ _ _ ha]
    · intro b hb x
      rw [he,right_mul _ _ _ hb,← he]
  have hv (x : Vertex A B) : (graph A B).Reachable (left A B 1) x := by
    obtain ⟨g,eg⟩ := vertex _ _ x
    have hg : g ∈ K := hk.symm ▸ Subgroup.mem_top g
    have hh : f g := by simpa only [one_mul] using (hg 1).mpr Reachable.rfl
    rcases eg with rfl|rfl
    · exact hh
    exact (he _).mp hh
  exact ⟨fun x y => (hv x).symm.trans (hv y)⟩

end CosetTree
end
end FreeCenter
