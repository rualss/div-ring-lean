module

public import FreeCenter.Hughes.Metric
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max

/-! Strict decrease of the support diameter in a relation, for
the free group version of `lem:coeff` in `rem:L537`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


namespace TreeDistance

variable {G : Type*} [Group G] (T : TreeDistance G)

/-- Diameter plus one, with cost zero for the empty support. -/
def cost (s : Finset G) := (s ×ˢ s).sup (fun x => T.d x.1 x.2 + 1)

theorem lt_cost {s : Finset G} {x y : G} (hx : x ∈ s) (hy : y ∈ s) :
    T.d x y < T.cost s :=
  Finset.le_sup (f := fun p : G × G => T.d p.1 p.2 + 1)
    (Finset.mem_product.mpr ⟨hx,hy⟩ : (x,y) ∈ s ×ˢ s)

theorem cost_attained {s : Finset G} (h : s.Nonempty) :
    ∃ x ∈ s, ∃ y ∈ s, T.cost s = T.d x y + 1 := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨⟨x,y⟩,hp,he⟩ := Finset.exists_mem_eq_sup (s ×ˢ s)
    ⟨(a,a), Finset.mem_product.mpr ⟨ha,ha⟩⟩ (fun p => T.d p.1 p.2 + 1)
  exact ⟨x,(Finset.mem_product.mp hp).1,y,(Finset.mem_product.mp hp).2,he⟩

/-- Two distinct right translates of the same nonempty support
cannot fit together in its own diameter. For the proof propagate
a diameter bound by the four-point inequality along all powers. -/
theorem unique_shift {s : Finset G} (hs : s.Nonempty) {g h : G}
    (hb : ∀ a ∈ s, ∀ b ∈ s, T.d (a*g) (b*h) < T.cost s) : g = h := by
  obtain ⟨x,hx,y,hy,he⟩ := T.cost_attained hs
  let f := g*h⁻¹
  have hc (a) (ha : a ∈ s) (b) (hbs : b ∈ s) : T.d (a*f) b < T.cost s := by
    rw [← T.right _ _ h, mul_assoc, show f * h = g from inv_mul_cancel_right _ _]
    exact hb a ha b hbs
  have hn (n : ℕ) (a) (ha : a ∈ s) (b) (hbs : b ∈ s) :
      T.d (a * f^n) b < T.cost s := by
    induction n generalizing a b with
    | zero => rw [pow_zero,mul_one]; exact T.lt_cost ha hbs
    | succ n ih =>
      have h₁ := ih x hx b hbs
      have h₂ := ih y hy b hbs
      have h₃ := hc a ha x hx
      have h₄ := hc a ha y hy
      have hf := T.four (a * f * f^n) b (x * f^n) (y * f^n)
      rw [T.right x y, T.right (a*f) x, T.right (a*f) y, T.symm b] at hf
      rw [pow_succ', ← mul_assoc]
      omega
  by_contra hne
  have hp := T.escape x f (mt mul_inv_eq_one.mp hne) (T.cost s)
  exact hp.not_ge (hn _ x hx x hx).le

/-- Consequence of the four-point inequality, at the sphere through z. -/
theorem near {x y z : G} {c : ℕ} (hx : T.d x 1 ≤ T.d z 1) (hy : T.d y 1 ≤ T.d z 1)
    (ha : T.d x z < c) (hb : T.d y z < c) : T.d x y < c := by
  have hf := T.four x y z 1
  rw [T.symm z y] at hf
  omega

theorem interior {x y z : G} {c : ℕ} (hx : T.d x 1 < T.d z 1) (hy : T.d y 1 < T.d z 1)
    (ha : T.d x z < c) (hb : T.d y z < c) : T.d x y + 1 < c := by
  have hf := T.four x y z 1
  rw [T.symm z y] at hf
  omega

end TreeDistance
end Hughes
end
end FreeCenter
