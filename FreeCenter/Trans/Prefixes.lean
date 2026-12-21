module

public import FreeCenter.Trans.Linear
public import FreeCenter.Intervals.Allocate

/-! The triangular change to nonempty prefixes and then to prescribed
coordinates in `prop:trans`, lines 1408–1425. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


variable {A D ι κ : Type*} [DivisionRing A] [DivisionRing D]

def prefixProd {G : Type*} [Monoid G] (x : ℕ → G) : ℕ → G
  | 0 => 1
  | n+1 => prefixProd x n * x n

theorem map_prefixProd {G H : Type*} [Monoid G] [Monoid H] {F : Type*}
    [FunLike F G H] [MonoidHomClass F G H] (f : F) (x : ℕ → G) (n) :
    f (prefixProd x n) = prefixProd (f ∘ x) n := by
  induction n with
  | zero => exact map_one _
  | succ n ih => rw [prefixProd, map_mul, ih, prefixProd]; rfl

theorem prefix_mem {G S : Type*} [Monoid G] [SetLike S G] [SubmonoidClass S G]
    {s : S} {x : ℕ → G} (h : ∀ i, x i ∈ s) (n) : prefixProd x n ∈ s := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem ih (h _)

variable {k : Type*} [Field k] [Algebra k A] [Algebra k D]

namespace FreeLetters

theorem prefixes {a : A →ₐ[k] D} {x : ι → ℕ → D}
    (h : FreeLetters a (fun p : ι × ℕ => x p.1 p.2)) :
    FreeLetters a (fun p : ι × ℕ => prefixProd (x p.1) (p.2+1)) := by
  let c := freeCoeff k A (ι × ℕ)
  let z := freeVar k A (ι × ℕ)
  let y (p : ι × ℕ) := match p.2 with
    | 0 => z (p.1,0)
    | n+1 => (z (p.1,n))⁻¹ * z (p.1,n+1)
  have hc := linked_coeff a c (fun p : ι × ℕ => x p.1 p.2) y
  have hl := linked_letter a c (fun p : ι × ℕ => x p.1 p.2) y
  apply FreeLetters.of_linked h.inverts hc _ (freeVar_free k A (ι × ℕ)).inverts
  rintro ⟨j,n⟩
  induction n with
  | zero =>
    simp only [prefixProd, one_mul]
    exact hl (j,0)
  | succ n ih =>
    have he := ih.mul (hl (j,n+1))
    have ht : z (j,n) * y (j,n+1) = z (j,n+1) :=
      mul_inv_cancel_left₀ ((freeVar_free k A (ι × ℕ)).distinct.2 _) _
    rw [ht] at he
    exact he

theorem finite_prefixes {a : A →ₐ[k] D} {x : ι → ℕ → D}
    (h : FreeLetters a (fun p : ι × ℕ => x p.1 p.2)) (m : ι → ℕ) :
    FreeLetters a (fun p : Σ j, Fin (m j) => prefixProd (x p.1) (p.2.val + 1)) := by
  let e (p : Σ j, Fin (m j)) := (p.1,p.2.val)
  have he : Function.Injective e := by
    rintro ⟨j,l⟩ ⟨k,r⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    change j = k at h₁
    subst k
    have h' : l = r := Fin.ext h₂
    rw [h']
  exact (prefixes h).reindex e he

/-- Prefix change and affine replacement with an independent reserve left over. -/
theorem prefix_rows {a : A →ₐ[k] D} {x : ι → ℕ → D} {z : κ → D}
    (h : FreeLetters a (Sum.elim (fun p : ι × ℕ => x p.1 p.2) z))
    {m n : ι → ℕ} (M : (p : ι) → Fin (m p) → Fin (n p) → A)
    (b : (p : ι) → Fin (n p) → A) (hr : ∀ p, RowSurjective (M p)) :
    FreeLetters a (Sum.elim (fun j : Σ p, Fin (n p) =>
      a (b j.1 j.2) + ∑ l : Fin (m j.1),
        prefixProd (x j.1) (l.val+1) * a (M j.1 l j.2)) z) := by
  have hf := finite_prefixes (x := x) h.left_of_sum m
  have hh := linear_blocks (a := a) (m := m) (n := n)
    (x := fun p j => prefixProd (x p) (j.val+1)) hf M b hr
  refine h.keep hh ?_
  intro j
  apply add_mem (Subfield.subset_closure (Or.inl ⟨_,rfl⟩))
  exact sum_mem fun l _ =>
    mul_mem (prefix_mem (fun t => Subfield.subset_closure (Or.inr ⟨(j.1,t),rfl⟩)) _)
      (Subfield.subset_closure (Or.inl ⟨_,rfl⟩))

end FreeLetters
end
end FreeCenter
