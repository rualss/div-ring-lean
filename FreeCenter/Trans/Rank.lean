module

public import FreeCenter.Trans.Span

/-! Full row rank descends through division embeddings and lifts
from any valid simultaneous specialization of the fresh letters.
This is the rank test at lines 1418–1421 of `prop:trans`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace RowSurjective

variable {A D : Type*} [DivisionRing A] [DivisionRing D]
  {ι κ : Type} [Fintype ι] [Fintype κ]


open MulOpposite Matrix

theorem retract (f : A →+* D) :
    ∃ r : D →+ A, (∀ a, r (f a) = a) ∧ (∀ x a, r (x * f a) = r x * a) := by
  let _ := Module.compHom D f.op
  let X : Unit → D := fun _ => 1
  have hx : LinearIndependent Aᵐᵒᵖ X := linearIndependent_unique_iff.mpr one_ne_zero
  let B := Module.Basis.span hx
  obtain ⟨r,hr⟩ := (B.constr ℕ (fun _ => (1 : A))).exists_extend
  have he : r 1 = 1 := by
    have := LinearMap.congr_fun hr (B ())
    rw [LinearMap.comp_apply,Submodule.subtype_apply,
      show (↑(B ()) : D) = X () from Module.Basis.coe_span_apply hx _,Module.Basis.constr_basis] at this
    exact this
  have h (x : D) (a : A) : r (x * f a) = r x * a := r.map_smul (op a) x
  exact ⟨r.toAddMonoidHom,fun a => by simpa [he] using h 1 a,h⟩

omit [Fintype κ] in
theorem pull {M : ι → κ → A} (f : A →+* D)
    (h : RowSurjective (fun i j => f (M i j))) : RowSurjective M := by
  obtain ⟨r,hr,hm⟩ := retract f
  intro y
  obtain ⟨b,hb⟩ := h (fun j => f (y j))
  exact ⟨r ∘ b,fun j => by simpa only [map_sum,hm,hr,Function.comp_apply] using congrArg r (hb j)⟩

theorem of_unit [DecidableEq κ] (M : ι → κ → D) (B : Matrix κ ι D)
    (hu : IsUnit (B * Matrix.of M)) : RowSurjective M := by
  obtain ⟨C,hC⟩ := hu
  intro y
  refine ⟨vecMul (vecMul y (↑C⁻¹ : Matrix κ κ D)) B,fun j => ?_⟩
  change vecMul _ (Matrix.of M) j = _
  rw [vecMul_vecMul,← hC,vecMul_vecMul,Units.inv_mul,vecMul_one]

theorem specialize {R : Type*} [Ring R] {i j : R →+* D} (hi : InvertsFull i)
    (e : A →+* D) (he : ∀ a, Linked i j (e a) (e a))
    {M M₀ : ι → κ → D} (hh : ∀ l t, Linked i j (M l t) (M₀ l t))
    (hm : ∀ l t, M₀ l t ∈ e.fieldRange) (hr : RowSurjective M₀) : RowSurjective M := by
  classical
  choose v hv using fun l t => RingHom.mem_fieldRange.mp (hm l t)
  have heq : (fun l t => e (v l t)) = M₀ := funext (fun l => funext (hv l))
  have hs : RowSurjective v := pull e (by rw [heq]; exact hr)
  choose b hb using fun t => hs (fun t' => if t=t' then 1 else 0)
  let B : Matrix κ ι D := Matrix.of (fun t l => e (b t l))
  have hu : B * Matrix.of M₀ = 1 := by
    ext a c
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [B,of_apply,← hv,← map_mul,← map_sum,hb,apply_ite e,map_one,map_zero]
  apply of_unit _ B
  apply MatrixLinked.unit (j := j) _ hi (show IsUnit (B * Matrix.of M₀) by rw [hu]; exact isUnit_one)
  apply MatrixLinked.of_entries
  intro a c
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact Linked.sum _ (fun l _ => (he _).mul (hh l c))

end RowSurjective
end
end FreeCenter
