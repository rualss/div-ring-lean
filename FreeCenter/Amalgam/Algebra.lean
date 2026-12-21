module

public import FreeCenter.Amalgam.Existence

/-! Central scalars and generation in the amalgamation theorem
(`base:cohn`, `lem:mono`). -/

@[expose] public section

namespace FreeCenter.Amalgam

universe u v w

variable {K : Type u} {A : Type v} {B : Type w} [DivisionRing K] [DivisionRing A]
  [DivisionRing B] (f : K →+* A) (g : K →+* B)

/-- The two factor images generate the fraction ring as a division ring. -/
theorem generate_fractions :
    Subfield.closure (Set.range (inLeft f g) ∪ Set.range (inRight f g)) = ⊤ := by
  apply top_unique
  rw [← (full f g).generates, Subfield.closure_le]
  rintro _ ⟨x, rfl⟩
  induction x using induction f g with
  | l a => exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
  | r b => exact Subfield.subset_closure (Or.inr ⟨b, rfl⟩)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy

/-- An element common to both centers still acts centrally. -/
theorem central (c : K) (ha : ∀ a, f c * a = a * f c)
    (hb : ∀ b, g c * b = b * g c) (z : (model f g).D) :
    inLeft f g (f c) * z = z * inLeft f g (f c) := by
  apply (full f g).central (a := left f g (f c)) _ z
  intro x
  induction x using induction f g with
  | l a => rw [← map_mul, ha, map_mul]
  | r b => rw [identify, ← map_mul, hb, map_mul]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]

variable {k : Type*} [Field k] [Algebra k A] [Algebra k B]

/-- Endow the actual fraction division ring with a central k-action.
The common K can be noncommutative, and need not be central on either side. -/
@[instance_reducible] noncomputable def algebra (k : Type*) [Field k] [Algebra k A] [Algebra k B]
    (e : ∀ a : k, ∃ c : K, f c = algebraMap k A a ∧ g c = algebraMap k B a) :
    Algebra k (model f g).D :=
  ((inLeft f g).comp (algebraMap k A)).toAlgebra' fun a z => by
    obtain ⟨c, hc, hc'⟩ := e a
    rw [RingHom.comp_apply, ← hc]
    exact central f g c (fun _ => by rw [hc]; exact Algebra.commutes _ _)
      (fun _ => by rw [hc']; exact Algebra.commutes _ _) z

variable [Algebra k K]

/-- Amalgamation over any division k-algebra with explicit embeddings
into a division k-algebra, with no change of the identified elements. -/
theorem amalgamate (a : K →ₐ[k] A) (b : K →ₐ[k] B) :
    ∃ (W : Type (max v w)) (_ : DivisionRing W) (_ : Algebra k W)
      (i : A →ₐ[k] W) (j : B →ₐ[k] W), i.comp a = j.comp b ∧
        Subfield.closure (Set.range i ∪ Set.range j) = ⊤ := by
  let f := a.toRingHom
  let g := b.toRingHom
  let _ := algebra f g k (fun x => ⟨algebraMap k K x, a.commutes x, b.commutes x⟩)
  let i : A →ₐ[k] (model f g).D := { toRingHom := inLeft f g, commutes' _ := rfl }
  let j : B →ₐ[k] (model f g).D :=
    { toRingHom := inRight f g
      commutes' := fun x => by
        change inRight f g (algebraMap k B x) = inLeft f g (algebraMap k A x)
        rw [← b.commutes, ← a.commutes]
        exact (agree f g _).symm }
  exact ⟨_, inferInstance, inferInstance, i, j, AlgHom.ext (agree f g), generate_fractions f g⟩

end FreeCenter.Amalgam
