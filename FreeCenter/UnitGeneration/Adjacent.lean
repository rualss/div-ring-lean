module

public import FreeCenter.UnitGeneration.Character

/-! The two adjacent conjugates of the coefficient group, and the
ring calculation in `lem:commutant`, lines 908–919. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

theorem transcendental_of_pow {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]
    {x : D} {n : ℕ} (ht : Transcendental k (x^n)) : Transcendental k x := by
  let K := generated k ({x} : Set D)
  let _ := generatedField k (V := D) (X := {x}) (Set.pairwise_singleton _ _)
  let t : K := ⟨x,subset_generated k _ rfl⟩
  let i := generatedMap k ({x} : Set D)
  have he : Transcendental k (i (t^n)) := by rw [map_pow]; exact ht
  have hh := (transcendental_map_iff i).mp he
  exact (transcendental_map_iff i (x := t)).mpr (fun h => hh (h.pow n))

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)

theorem trans₀ (h : Transcendental k (T.c : T.E)) : Transcendental k (T.s₀ : T.A) := by
  apply transcendental_of_pow (n := 2)
  rw [pow_two,T.sq₀]
  exact (transcendental_map_iff T.f).mpr h

theorem trans₁ (h : Transcendental k (T.c : T.E)) : Transcendental k (T.s₁ : T.B) := by
  apply transcendental_of_pow (n := 2)
  rw [pow_two,T.sq₁]
  exact (transcendental_map_iff T.g).mpr h

theorem u_t : Commute T.u T.tD := commute_one_add T.u_val (.refl _)
theorem u_s : MulAut.conj T.u T.sD = T.tD*T.sD :=
  conjugate_reflection T.u_val T.sD_reflect

theorem exchange_u (x : T.E) : (T.u : T.D)*T.inE x =
    T.inE (T.σ x)*T.u + (T.inE x - T.inE (T.σ x)) := by
  rw [u_val,add_mul,mul_add,one_mul,mul_one,exchange]
  abel

theorem adjacent_add (x : T.E) :
    ad T.u (T.inE x) = T.inE (T.σ x) + (T.inE x - T.inE (T.σ x)) * (↑T.u⁻¹ : T.D) := by
  rw [ad_apply,exchange_u,add_mul,Units.mul_inv_cancel_right]

theorem adjacent_mul (x : T.Eˣ) :
    ad T.u (T.inE x) * T.inE ((T.σ x)⁻¹ - (x : T.E)⁻¹) =
      T.inE ((x : T.E) - T.σ x) * ad T.u⁻¹ (T.inE (T.σ x)⁻¹) := by
  let a := T.inE (x : T.E)
  let b := T.inE (T.σ x)
  have hn : a ≠ 0 := (T.inU x).ne_zero
  have hm : b ≠ 0 := (T.inU (umap T.σ.toAlgHom x)).ne_zero
  have he : a-b = T.u*a - b*T.u := by
    unfold a b
    rw [exchange_u,add_sub_cancel_left]
  have hi : b⁻¹-a⁻¹ = b⁻¹*T.u - T.u*a⁻¹ := by
    have hh := T.exchange_u (x : T.E)⁻¹
    rw [map_inv₀ T.σ,map_inv₀ T.inE,map_inv₀ T.inE] at hh
    change (T.u : T.D)*a⁻¹ = b⁻¹*T.u + (a⁻¹-b⁻¹) at hh
    rw [hh]
    abel
  rw [map_sub,map_sub,map_inv₀,map_inv₀,ad_apply,ad_apply,inv_inv]
  change ((T.u : T.D)*a*↑T.u⁻¹)*(b⁻¹-a⁻¹) = (a-b)*(↑T.u⁻¹*b⁻¹*T.u)
  rw [hi,he,mul_sub,sub_mul,← mul_assoc _ (T.u : T.D) a⁻¹,Units.inv_mul_cancel_right,
    mul_assoc (T.u : T.D) a a⁻¹,mul_inv_cancel₀ hn,mul_one]
  rw [mul_assoc b (T.u : T.D)]
  simp only [mul_assoc,Units.mul_inv_cancel_left,mul_inv_cancel_left₀ hm]

theorem adjacent_formula (x : T.Eˣ) (hx : (x : T.E) ≠ T.σ x) :
    ad T.u (T.inE x) = T.inE ((x : T.E) - T.σ x) *
      ad T.u⁻¹ (T.inE (T.σ x)⁻¹) * (T.inE ((T.σ x)⁻¹ - (x : T.E)⁻¹))⁻¹ := by
  rw [← T.adjacent_mul,mul_inv_cancel_right₀]
  exact (map_ne_zero_iff T.inE T.inE.toRingHom.injective).mpr
    (sub_ne_zero.mpr (fun he => hx (inv_injective he.symm)))

def backward (x : T.Eˣ) : T.Eˣ := (umap T.σ.toAlgHom x)⁻¹

theorem backward_onto : Function.Surjective T.backward := by
  intro x
  refine ⟨umap T.σ.symm.toAlgHom x⁻¹,?_⟩
  have he : umap T.σ.toAlgHom (umap T.σ.symm.toAlgHom x⁻¹) = x⁻¹ :=
    Units.ext (T.σ.apply_symm_apply _)
  rw [backward,he,inv_inv]

theorem adjacent_unit (x : T.Eˣ) (hx : (x : T.E) ≠ T.σ x) :
    ∃ a b, MulAut.conj T.u (T.inU x) =
      T.inU a * MulAut.conj T.u⁻¹ (T.inU (T.backward x)) * T.inU b := by
  let a := Units.mk0 _ (sub_ne_zero.mpr hx)
  let b := Units.mk0 _ (sub_ne_zero.mpr (show (T.σ x)⁻¹ ≠ (x : T.E)⁻¹ from
    fun he => hx (inv_injective he.symm)))
  refine ⟨a,b⁻¹,Units.ext ?_⟩
  rw [Units.val_mul,Units.val_mul,← ad_unit,← ad_unit,T.inU_val,T.adjacent_formula x hx,
    T.inU_val,T.inU_val,T.inU_val,Units.val_inv_eq_inv_val, map_inv₀ T.inE (b : T.E),
    backward,Units.val_inv_eq_inv_val]
  rfl

theorem adjacent_fixed (x : T.Eˣ) (hx : (x : T.E) = T.σ x) :
    Commute T.u (T.inU x) := commute_one_add T.u_val
      (Units.ext ((T.exchange x).trans (by rw [← hx]; rfl)))

end Twins
end
end FreeCenter
