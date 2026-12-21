module

public import FreeCenter.Density.Weight
public import FreeCenter.Central.Main

/-! Continuity and sign of the character in `lem:density`(b).
The letter δ is already used for t−1 in the module construction,
so this character has Lean name `indexChar`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Series Plane Filter Topology

theorem continuous_index : Continuous T.indexChar := by
  apply continuous_of_continuousAt_one
  have ha : (1 : Mat T.Series) 0 0 ≠ 0 := by simp
  have hd : schur (1 : Mat T.Series) ≠ 0 := by rw [schur_one]; exact one_ne_zero
  have h₀ : ∀ᶠ g : T.MatUnits in 𝓝 1, g.val 0 0 ≠ 0 ∧
      ord (g.val 0 0) = ord ((1 : Mat T.Series) 0 0) :=
    by
      have he : Tendsto (fun g : T.MatUnits => g.val 0 0) (𝓝 1)
          (𝓝 ((1 : Mat T.Series) 0 0)) := ((entry 0 0).comp Units.continuous_val).continuousAt
      exact he.eventually (Series.locally ha)
  have h₁ : ∀ᶠ g : T.MatUnits in 𝓝 1, schur g.val ≠ 0 ∧
      ord (schur g.val) = ord (schur (1 : Mat T.Series)) :=
    by
      have he : Tendsto (fun g : T.MatUnits => schur g.val) (𝓝 1)
          (𝓝 (schur (1 : Mat T.Series))) :=
        (continuous_schur ha).tendsto.comp Units.continuous_val.continuousAt
      exact he.eventually (Series.locally hd)
  apply (continuousAt_const (y := (1 : Multiplicative ℤ))).congr
  filter_upwards [h₀,h₁] with g h k
  change (0 : ℤ) = weight g
  rw [weight_pivot h.1,h.2,k.2,schur_one]
  simp [ord_one]

theorem open_H : IsOpen (T.H : Set T.MatUnits) :=
  (isOpen_discrete ({1} : Set (Multiplicative ℤ))).preimage T.continuous_index

theorem closed_H : IsClosed (T.H : Set T.MatUnits) :=
  (isClosed_singleton (X := Multiplicative ℤ) (x := 1)).preimage T.continuous_index

theorem weight_mapped (g : T.Dˣ) :
    degree (T.indexChar.comp T.matrixUnits) g = weight (T.matrixUnits g) := rfl

theorem row_u : (T.matrixUnits T.u).val =
    !![1 + (Series.t T : T.Series),0;0,1 + (Series.t T : T.Series)⁻¹] := by
  have he := T.matrix_Q (1 + T.tQ)
  change T.matrix (1 + T.tD) = _
  simpa only [Subfield.coe_add,Subfield.coe_one,map_add,map_one,τQ_t,map_inv₀,embed_t] using! he

namespace Series

theorem t_single : (t T : T.Series) = single T 1 1 := rfl

theorem ord_t : ord (t T : T.Series) = 1 := ord_single _ one_ne_zero

theorem ord_plus : 1 + (t T : T.Series) ≠ 0 ∧ ord (1 + (t T : T.Series)) = 0 := by
  have h : AtLeast (ord (1 : T.Series)+1) (1 + (t T : T.Series) - 1) := by
    rw [add_sub_cancel_left,ord_one,zero_add,t_single]
    exact single_bound _ _ _
  simpa only [ord_one] using agree one_ne_zero h

theorem ord_plus_inv : ord (1 + (t T : T.Series)⁻¹) = -1 := by
  have he : 1 + (t T : T.Series)⁻¹ = (1 + (t T : T.Series)) * (t T : T.Series)⁻¹ := by
    rw [add_mul,one_mul,mul_inv_cancel₀ (t T).ne_zero,add_comm]
  rw [he,ord_mul (ord_plus T).1 (inv_ne_zero (t T).ne_zero),ord_inv (t T).ne_zero,
    (ord_plus T).2,ord_t,zero_add]

end Series

theorem weight_u : weight (T.matrixUnits T.u) = -1 := by
  have ha : (T.matrixUnits T.u).val 0 0 ≠ 0 := by rw [T.row_u]; exact (ord_plus T).1
  rw [weight_pivot ha,T.row_u,schur_triangle (by rfl)]
  exact (congrArg₂ (· + ·) (ord_plus T).2 (ord_plus_inv T)).trans (zero_add _)

theorem weight_N {x : T.Dˣ} (hx : x ∈ T.N) : weight (T.matrixUnits x) = 0 :=
  Group.Abelianization.commutator_le_ker (T.indexChar.comp T.matrixUnits) hx

theorem character (h : T.Rich) (x : T.Dˣ) :
    degree T.indexChar (T.matrixUnits x) = -degree T.χ x := by
  let n := degree T.χ x
  have hp (f : T.Dˣ →* Multiplicative ℤ) : degree f (T.u ^ (-n)) = -n * degree f T.u := by
    rw [degree,map_zpow,toAdd_zpow,smul_eq_mul]
    rfl
  have hk : x * T.u ^ (-n) ∈ T.N := by
    rw [← T.kernel h,← degree_eq_zero,degree_mul,hp,T.degree_u h.diff,mul_one]
    exact add_neg_cancel n
  have he : degree (T.indexChar.comp T.matrixUnits) (x * T.u ^ (-n)) = 0 := T.weight_N hk
  rw [degree_mul,hp,T.weight_mapped T.u,T.weight_u] at he
  change degree (T.indexChar.comp T.matrixUnits) x = -n
  omega

theorem in_H_iff (h : T.Rich) (x : T.Dˣ) : T.matrixUnits x ∈ T.H ↔ x ∈ T.N := by
  rw [H,← degree_eq_zero,T.character h,neg_eq_zero,degree_eq_zero,T.kernel h]

end Twins
end
end FreeCenter
