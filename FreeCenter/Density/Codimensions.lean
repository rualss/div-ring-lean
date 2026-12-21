module

public import FreeCenter.Density.RelativeIndex
public import FreeCenter.Density.Lattice

/-! Identification of the continuous character of `lem:density`
with the index of the integral lattice W, lines 1280–1284. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam MulOpposite

namespace Twins
namespace Lattice

open Series Plane

variable {k : Type v} [Field k] (T : Twins.{u} k)

local notation "V" => Fin 2 → T.Series

open RelativeIndex

attribute [local instance] scalars commutes

def Computes (g : T.MatUnits) := Index (W T) (image T g) (weight g)

theorem invariant {g : T.MatUnits} (h : image T g = W T) (h' : weight g = 0) : Computes T g := by
  rw [Computes,h,h']
  exact Index.self _

theorem unit : Computes T 1 := invariant T (image_one T) (weight_one T)

variable {T}

theorem Computes.mul {g h : T.MatUnits} (hg : Computes T g) (hh : Computes T h) :
    Computes T (g*h) := by
  have he := Index.map hh (action T g)
  change Index (image T g) _ _ at he
  rw [image_mul] at he
  rw [Computes,weight_mul]
  exact Index.add hg he

theorem Computes.inv {g : T.MatUnits} (hg : Computes T g) : Computes T g⁻¹ := by
  have he := Index.map (Index.symm hg) (action T g⁻¹)
  rw [image_mul,inv_mul_cancel,image_one] at he
  rw [Computes,weight_inv]
  exact he

theorem Computes.pow {g : T.MatUnits} (hg : Computes T g) (n : ℕ) : Computes T (g^n) := by
  induction n with
  | zero => rw [pow_zero]; exact unit T
  | succ n ih => rw [pow_succ]; exact ih.mul hg

theorem Computes.zpow {g : T.MatUnits} (hg : Computes T g) (n : ℤ) : Computes T (g^n) := by
  cases n with
  | ofNat m => exact hg.pow m
  | negSucc m => rw [zpow_negSucc]; exact (hg.pow _).inv

variable (T)

theorem swap_index : Computes T swap := invariant T (fixed_swap T) (weight_swap T)

theorem shift_index : Computes T (diag (Series.t T) 1) := by
  let d := diag (Series.t T) 1
  have he : (W T ⧸ cut (W T) (image T d)) ≃ₗ[T.Eᵐᵒᵖ] T.Eᵐᵒᵖ :=
    (Submodule.quotEquivOfEq _ _ (residue_ker T).symm).trans
      ((residue T).quotKerEquivOfSurjective (residue_surjective T))
  have hl : image T d ≤ W T := fun x hx => ((mem_shift T x).mp hx).1
  refine ⟨Module.Finite.equiv he.symm,(included hl).1,?_⟩
  have he' : dim (W T) (image T d) = 1 := he.finrank_eq.trans (Module.finrank_self _)
  rw [he',(included hl).2,weight_diag,ord_t,Units.val_one,ord_one]
  simp

/-- All orders arise as powers of the variable. -/
theorem order_power (n : ℤ) : ord (↑((Series.t T)^n) : T.Series) = n := by
  rw [Units.val_zpow_eq_zpow_val,Series.power,ord_single _ one_ne_zero]

theorem powers_index (n : ℤ) : Computes T (diag ((Series.t T)^n) 1) := by
  let e : T.Seriesˣ →* T.MatUnits :=
    { toFun := fun a => diag a 1
      map_one' := diag_one
      map_mul' := fun a b => by rw [diag_mul,mul_one] }
  have he := (shift_index T).zpow n
  change Computes T (e (Series.t T) ^ n) at he
  rw [← map_zpow] at he
  exact he

theorem first_diagonal (a : T.Seriesˣ) : Computes T (diag a 1) := by
  let n := ord (a : T.Series)
  let d := (Series.t T)^n
  have hd : ord (↑(a*d⁻¹) : T.Series) = 0 := by
    rw [Units.val_mul,ord_mul a.ne_zero (d⁻¹).ne_zero,Units.val_inv_eq_inv_val,
      ord_inv d.ne_zero,order_power,add_neg_cancel]
  have hi : Computes T (diag (a*d⁻¹) 1) := invariant T
    (fixed_diag T _ _ hd (ord_one T)) (by rw [weight_diag,hd,Units.val_one,ord_one,add_zero])
  have he := hi.mul (powers_index T n)
  change Computes T (diag (a*d⁻¹) 1 * diag d 1) at he
  rwa [diag_mul,inv_mul_cancel_right,one_mul] at he

theorem diagonal (a b : T.Seriesˣ) : Computes T (diag a b) := by
  have hh : Computes T (diag 1 b) := by
    rw [← swap_diag]
    exact ((swap_index T).mul (first_diagonal T b)).mul (swap_index T)
  have he := (first_diagonal T a).mul hh
  rwa [diag_mul,mul_one,one_mul] at he

theorem lower (x : T.Series) : Computes T (low x) := by
  let a := (Series.t T) ^ ord x
  have ht : AtLeast 0 ((↑a⁻¹ : T.Series) * x) :=
    (val_bound T a x).mpr (by rw [show ord (a : T.Series) = ord x from order_power _ _]; exact ord_bound x)
  have hh : Computes T (low (↑a⁻¹ * x)) :=
    invariant T (fixed_low T _ ht) (weight_low ..)
  have he := ((diagonal T 1 a).mul hh).mul (diagonal T 1 a).inv
  rw [← MulAut.conj_apply,diag_low,inv_one,Units.val_one,mul_one,Units.mul_inv_cancel_left] at he
  exact he

/-- The pivot character agrees with the codimension formula in the
proof of `lem:density`, including finiteness of both codimensions. -/
theorem formula (g : T.MatUnits) :
    Index (W T) (image T g) (degree T.indexChar g) := by
  change Computes T g
  induction g using Plane.induction with
  | low_case x => exact lower T x
  | diag_case a b => exact diagonal T a b
  | swap_case => exact swap_index T
  | mul_case _ _ hg hh => exact hg.mul hh


theorem codimensions (g : T.MatUnits) :
    let U := W T ⊓ image T g
    let W₁ := W T ⧸ U.comap (W T).subtype
    let W₂ := image T g ⧸ U.comap (image T g).subtype
    Module.Finite T.Eᵐᵒᵖ W₁ ∧ Module.Finite T.Eᵐᵒᵖ W₂ ∧
      degree T.indexChar g = (Module.finrank T.Eᵐᵒᵖ W₁ : ℤ) - Module.finrank T.Eᵐᵒᵖ W₂ := by
  have he := formula T g
  have h₁ := RelativeIndex.cut_inf (W T) (image T g)
  have h₂ : RelativeIndex.cut (image T g) (W T ⊓ image T g) =
      RelativeIndex.cut (image T g) (W T) := by rw [inf_comm,RelativeIndex.cut_inf]
  unfold RelativeIndex.cut at h₁ h₂
  dsimp only
  rw [h₁,h₂]
  exact ⟨he.left,he.right,he.value⟩

end Lattice
end Twins
end
end FreeCenter
