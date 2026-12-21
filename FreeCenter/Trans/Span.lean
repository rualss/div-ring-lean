module

public import FreeCenter.Trans.Words

/-! Full row rank for a finite initial segment of the alternating
prefixes in `prop:trans`. Apply negative translations to preimages
of the coordinate vectors, which are fixed by the shift. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open FreeCenter.Trans

variable {n : ℕ}

open Filter

variable (b : Bool) (X : Fin n → T.A)

def plain (m : ℕ) (i : Fin m) := T.rows b X (T.omegaWord (i.val+1))

def width (m) := Submodule.span T.E (Set.range (T.plain b X m))

theorem prefix_mem (i : ℕ) :
    ∀ᶠ m in atTop, T.rows b X (T.omegaWord (i+1)) ∈ T.width b X m := by
  filter_upwards [eventually_gt_atTop i] with m hm
  exact Submodule.subset_span ⟨⟨i,hm⟩,rfl⟩

theorem eventual_row (r : T.R) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ m in atTop,
      T.rows b X (↑(T.t ^ (-(l : ℤ))) * r) ∈ T.width b X m := by
  induction r using T.laurent_induction with
  | sum a c ha hc =>
    filter_upwards [ha,hc] with l hl hl'
    filter_upwards [hl,hl'] with m hm hm'
    rw [mul_add,map_add]
    exact add_mem hm hm'
  | monomial a d =>
    have he (l : ℕ) :
        (↑(T.t ^ (-(l : ℤ))) : T.R) * (T.i a * ↑(T.t ^ d)) =
        T.i ((T.σ ^ (-(l : ℤ))) a) * ↑(T.t ^ (-(l : ℤ)+d)) := by
      rw [← mul_assoc,move_t,mul_assoc,← Units.val_mul,← zpow_add]
    constructor
    · filter_upwards [eventually_gt_atTop d.toNat] with l hl
      obtain ⟨i,hi⟩ := (T.tails (-(l:ℤ)+d) (by omega)).1
      rw [he,← hi,rows_scale]
      exact (T.prefix_mem b X i).mono (fun m h => (T.width b X m).smul_mem _ h)
    · filter_upwards [eventually_gt_atTop d.toNat] with l hl
      obtain ⟨i,hi⟩ := (T.tails (-(l:ℤ)+d) (by omega)).2
      rw [← mul_assoc,he,mul_assoc,← Units.val_mul,← hi,rows_scale]
      exact (T.prefix_mem b X i).mono (fun m h => (T.width b X m).smul_mem _ h)

variable {X}

theorem shift_fixed_row {r : T.R} (h : ∀ j, T.σ (T.rows b X r j) = T.rows b X r j)
    (l : ℕ) : T.rows b X (↑(T.t ^ (-(l : ℤ))) * r) = T.rows b X r := by
  induction l with
  | zero => simp
  | succ l ih =>
    have he (j) (s : T.R) :
        T.rows b X (↑T.t * s) j = T.σ (T.rows b X s j) := by
      rw [rows_smul,mul_smul,vector_shift,rows_smul]
    funext j
    apply T.σ.injective
    rw [← he,h,← mul_assoc,← Units.val_mul]
    nth_rw 1 [← zpow_one T.t]
    rw [← zpow_add,show (1:ℤ) + -↑(l+1) = -(l : ℤ) by omega,ih]

theorem plain_rank (hx : LinearIndependent T.Δᵐᵒᵖ X) :
    ∀ᶠ m in atTop, RowSurjective (T.plain b X m) := by
  let B := Pi.basisFun T.E (Fin (n*2))
  have hi (i) : ∀ᶠ m in atTop, B i ∈ T.width b X m := by
    obtain ⟨r,hr⟩ := T.rows_surj b hx (B i)
    have h (j) : T.σ (T.rows b X r j) = T.rows b X r j := by
      rw [hr,Pi.basisFun_apply,Pi.single_apply]
      split <;> simp
    obtain ⟨l,hl⟩ := (T.eventual_row b X r).exists
    rwa [T.shift_fixed_row b h l,hr] at hl
  filter_upwards [eventually_all.mpr hi] with m hm
  have hw : ⊤ ≤ T.width b X m := by
    rw [← B.span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact hm _
  intro y
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun T.E).mp (hw (show y ∈ ⊤ from Submodule.mem_top))
  exact ⟨c,fun j => by simpa [Finset.sum_apply] using congrFun hc j⟩

theorem both_ranks (X : Bool → Fin n → T.A)
    (hx : ∀ b, LinearIndependent T.Δᵐᵒᵖ (X b)) :
    ∃ m : ℕ, ∀ b, RowSurjective (T.plain b (X b) m) :=
  (eventually_all.mpr (fun b => T.plain_rank b (hx b))).exists

end Twins
end
end FreeCenter
