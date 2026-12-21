module

public import FreeCenter.Recovery.Diagram

/-! Simultaneous generic choices for `lem:uce` and
`prop:additive`. Membership in the transcendental locus is
enforced by conjugacy to a fixed transcendental unit. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


open Diagram Term

namespace Diagram

theorem single {x y : V} (hx : Transcendental k x) (hy : Transcendental k y) (J : Type) :
    Possible k (fun _ : J => x) (fun _ => y) := by
  obtain ⟨W,_,_,i,u,hu⟩ := transcendental_conj_extension hx hy
  exact ⟨W,inferInstance,inferInstance,i,u,fun _ => hu⟩

theorem free_pair {a b : Bool → V} (ha : FreeLetters (Algebra.ofId k V) a)
    (hb : FreeLetters (Algebra.ofId k V) b) : Possible k a b := by
  obtain ⟨f,_,hf,_⟩ := ha.embedding
  obtain ⟨g,_,hg,_⟩ := hb.embedding
  obtain ⟨W,_,_,i,u,hu⟩ := conj_extension f g
  exact ⟨W,inferInstance,inferInstance,i,u,fun j => by rw [← hf,hu,hg]⟩

theorem free_affine (a : Vˣ) (b : V) :
    FreeLetters (freeCoeff k V Unit) (fun _ : Unit =>
      freeCoeff k V Unit a * freeVar k V Unit () + freeCoeff k V Unit b) := by
  have hh := (freeVar_free k V Unit).affine (fun _ => (a : V)) (fun _ => 1) (fun _ => b)
    (fun _ => a.ne_zero) (fun _ => one_ne_zero)
  convert hh using 1
  funext j
  cases j
  rw [map_one,mul_one]

theorem free_times (a : Vˣ) :
    FreeLetters (freeCoeff k V Unit) (fun _ : Unit =>
      freeCoeff k V Unit a * freeVar k V Unit ()) := by
  simpa only [map_zero,add_zero] using free_affine (k := k) a 0

theorem pair_over {W : Type*} [DivisionRing W] [Algebra k W]
    {i : V →ₐ[k] W} {y : W} (hy : FreeLetters i (fun _ : Unit => y))
    {x : V} (hx : Transcendental k x) :
    FreeLetters (Algebra.ofId k W) (pairLetters (i x) y) := by
  have hh := ((free_singleton_iff k x).mpr hx).join hy
  have he : i.comp (Algebra.ofId k V) = Algebra.ofId k W := AlgHom.ext i.commutes
  rw [he] at hh
  exact FreeLetters.pair_of_sum hh

end Diagram

variable {J : Type} [Finite J]

theorem EC.affine (h : EC k V) {t : Vˣ} (ht : TransUnit k t)
    (a : J → Vˣ) (b : J → V) :
    ∃ z : Vˣ, ∀ j, Transcendental k ((a j : V)*z+b j) := by
  let i := freeCoeff k V Unit
  let A (j : J) (_ : Unit) : Expr V := param t.val
  let B (j : J) (_ : Unit) : Expr V := param (a j).val * var () + param (b j)
  have he (j : J) : Possible k (plug i.toRingHom (freeVar k V Unit ()) ∘ A j)
      (plug i.toRingHom (freeVar k V Unit ()) ∘ B j) :=
    Diagram.single ((transcendental_map_iff i).mpr ht) ((free_affine (k := k) (a j) (b j)).transcendental ()) _
  obtain ⟨z,_,hz⟩ := h.auxiliary i ((freeVar_free k V Unit).distinct.2 ()) A B ∅ Set.finite_empty
    (by simp) he
  refine ⟨z,fun j => ?_⟩
  obtain ⟨p,hp⟩ := hz j
  have hh : ad p t = (a j : V)*z+b j := hp ()
  rw [← hh]
  exact ht.conj p

theorem EC.generic_units (h : EC k V) {t : Vˣ} (ht : TransUnit k t) (a : J → Vˣ) :
    ∃ z : Vˣ, ∀ j, TransUnit k (a j*z) := by
  obtain ⟨z,hz⟩ := h.affine ht a (fun _ => 0)
  exact ⟨z,fun j => by simpa only [TransUnit,Units.val_mul,add_zero] using hz j⟩

/-- All the changes (x²,y) ↦ (x,xy) simultaneously, for
y = a z with the same z and any prescribed finite family. -/
theorem EC.auxiliary_pairs (h : EC k V) (x a : J → Vˣ) (hx : ∀ j, TransUnit k (x j)) :
    ∃ z : Vˣ, ∀ j, TransUnit k (a j*z) ∧ ∃ g : Vˣ,
      MulAut.conj g (x j ^ 2) = x j ∧ MulAut.conj g (a j*z) = x j*(a j*z) := by
  let i := freeCoeff k V Unit
  let Y (j : J) : Expr V := param (a j).val * var ()
  let A : J ⊕ J → Bool → Expr V
    | .inl j,_ => param (x j).val
    | .inr j,b => if b then Y j else param (x j ^ 2 : Vˣ).val
  let B : J ⊕ J → Bool → Expr V
    | .inl j,_ => Y j
    | .inr j,b => if b then param (x j).val * Y j else param (x j).val
  let u := freeVar k V Unit ()
  have he (j) : Possible k (plug i.toRingHom u ∘ A j) (plug i.toRingHom u ∘ B j) := by
    rcases j with j|j
    · exact Diagram.single ((transcendental_map_iff i).mpr (hx j))
        ((free_times (k := k) (a j)).transcendental ()) _
    · have h₀ := pair_over (free_times (k := k) (a j)) ((hx j).pow (n := 2) (by decide))
      have h₁ := (pair_over (free_times (k := k) (a j)) (hx j)).pair_mul_left
      convert Diagram.free_pair h₀ h₁ using 1 <;> funext b <;> cases b <;> rfl
  obtain ⟨z,_,hz⟩ := h.auxiliary i ((freeVar_free k V Unit).distinct.2 ()) A B ∅ Set.finite_empty
    (by simp) he
  refine ⟨z,fun j => ?_⟩
  obtain ⟨p,hp⟩ := hz (.inl j)
  obtain ⟨g,hg⟩ := hz (.inr j)
  have hy : MulAut.conj p (x j) = a j*z := Units.ext (hp false)
  exact ⟨hy ▸ (hx j).conj p,g,Units.ext (hg false),Units.ext (hg true)⟩

end
end FreeCenter
