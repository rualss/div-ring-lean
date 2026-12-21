module

public import FreeCenter.Trans.Serve

/-! Transitivity on all right Δ-independent tuples, `prop:trans`.
The interval family used here is the same one used for `thm:graph`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open FreeCenter.Trans

variable {n : ℕ}

def UnitTransitive : Prop := ∀ {n : ℕ} (X Y : Fin n → T.A),
  LinearIndependent T.Δᵐᵒᵖ X → LinearIndependent T.Δᵐᵒᵖ Y →
  ∃ κ : T.Rˣ, ∀ i, (κ : T.R) • X i = Y i

theorem UnitTransitive.finite {T : Twins.{u} k} (h : T.UnitTransitive)
    {J : Type*} [Finite J] (X Y : J → T.A)
    (hx : LinearIndependent T.Δᵐᵒᵖ X) (hy : LinearIndependent T.Δᵐᵒᵖ Y) :
    ∃ κ : T.Rˣ, ∀ i, (κ : T.R) • X i = Y i := by
  let e := (Finite.equivFin J).symm
  obtain ⟨κ,hκ⟩ := h (X ∘ e) (Y ∘ e) (hx.comp e e.injective) (hy.comp e e.injective)
  exact ⟨κ,fun i => by obtain ⟨j,rfl⟩ := e.surjective i; exact hκ j⟩

theorem vector_equation {X Y : Fin n → T.A}
    (h : ∀ j, T.τ (T.vector true Y j) =
      T.vector false X j * (if (idx n j).2 then 1 else (↑T.c⁻¹ : T.E))) :
    X = (T.s : T.R) • Y := by
  have he (i : Fin n) (b : Bool) :
      T.τ (T.encode Y (i,!b)) = T.encode X (i,b) * (if b then 1 else (↑T.c⁻¹ : T.E)) := by
    simpa [vector,order] using! h ((idx n).symm (i,b))
  funext i
  obtain ⟨⟨a,b⟩,ha⟩ := T.coords.surjective (X i)
  obtain ⟨⟨c,d⟩,hc⟩ := T.coords.surjective (Y i)
  have he₀ := he i false
  have he₁ := he i true
  change T.τ (T.coords.symm (Y i)).2 = (T.coords.symm (X i)).1 * (↑T.c⁻¹ : T.E) at he₀
  change T.τ (T.coords.symm (Y i)).1 = (T.coords.symm (X i)).2 * 1 at he₁
  simp only [← ha,← hc,AddEquiv.symm_apply_apply,mul_one] at he₀ he₁
  rw [Pi.smul_apply,← ha,← hc,T.smul_s,T.letter_coords,he₀,he₁,Units.inv_mul_cancel_right]

theorem transitive_of_rows
    (h : ∀ {n : ℕ} (X : Bool → Fin n → T.A) (m : ℕ),
      (∀ b, RowSurjective (T.plain b (X b) m)) →
      ∃ P : Bool → T.Rˣ, ∀ j : Fin (n*2),
        T.τ (T.rows true (X true) (P true) j) =
          T.rows false (X false) (P false) j * (if (idx n j).2 then 1 else (↑T.c⁻¹ : T.E))) :
    T.UnitTransitive := by
  intro n X Y hx hy
  let W := fun b : Bool => if b then Y else X
  have hw (b) : LinearIndependent T.Δᵐᵒᵖ (W b) := by cases b; exact hx; exact hy
  obtain ⟨m,hm⟩ := T.both_ranks W hw
  obtain ⟨P,hP⟩ := h W m hm
  have he : (P false : T.R) • X = (T.s : T.R) • ((P true : T.R) • Y) :=
    T.vector_equation hP
  refine ⟨(P true)⁻¹*T.s⁻¹*P false,fun i => ?_⟩
  have he' := congrFun he i
  simp only [Pi.smul_apply] at he'
  rw [Units.val_mul,Units.val_mul,mul_smul,he',mul_smul,← mul_smul (↑T.s⁻¹ : T.R),Units.inv_mul,
    one_smul,← mul_smul,Units.inv_mul,one_smul]

end Twins

namespace Limits

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : Intervals S}
    (L : Limits I.toIntervalChain)

/-- Precisely the omitted first factor in lines 1411–1414. -/
theorem first_omitted (d : ℕ) (x : S.P.E) :
    (↑L.twins.s'⁻¹ : L.twins.R) * L.twins.i (L.pt (-(d:ℤ)) x) =
      L.twins.i (L.pt ((d:ℤ)+1) (S.P.θ.symm x)) * ↑L.twins.s'⁻¹ := by
  apply (Units.mul_right_inj L.twins.s').mp
  rw [Units.mul_inv_cancel_left,← mul_assoc,Twins.exchange_s',Units.mul_inv_cancel_right]
  have he : L.σ (L.τ (L.pt ((d:ℤ)+1) (S.P.θ.symm x))) = L.pt (-↑d) x := by
    rw [tau_pt,sigma_pt,AlgEquiv.apply_symm_apply,show -((d:ℤ)+1)+1 = -↑d by omega]
  exact congrArg L.twins.i he.symm

theorem unit_transitive : L.twins.UnitTransitive := by
  apply L.twins.transitive_of_rows
  intro n X m hm
  obtain ⟨s,hs⟩ := L.support_exists X m
  exact L.scheduled_units X hs (r := s+m+1) (by omega) hm

end Limits
end
end FreeCenter
