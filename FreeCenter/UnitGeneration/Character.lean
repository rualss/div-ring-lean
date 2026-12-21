module

public import FreeCenter.UnitGeneration.BUnits

/-! Generating the whole unit group with the ring units and u.
The first assertions of `lem:commutant`, lines 898–902. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


def Aunits := umap T.inA
def Bunits := umap T.inB

theorem inU_val (x) : (T.inU x : T.D) = T.inE x := rfl
theorem inU_R (x) : T.inR (T.j x) = T.inU x := rfl
theorem Aunits_R (x) : T.inR (T.j₀ x) = T.Aunits x := rfl
theorem Bunits_R (x) : T.inR (T.j₁ x) = T.Bunits x := rfl
theorem Aunits_even (x) : T.Aunits (umap T.f x) = T.inU x := rfl
theorem Bunits_even (x) : T.Bunits (umap T.g x) = T.inU x := Units.ext (T.inB_base _)

theorem exchange (x : T.E) : (T.tD : T.D) * T.inE x = T.inE (T.σ x) * T.tD :=
  (ad_eq_iff ..).mp (T.ad_t x)

theorem inU_conj (x : T.Eˣ) :
    MulAut.conj T.tD (T.inU x) = T.inU (umap T.σ.toAlgHom x) := Units.ext (T.ad_t x)
theorem inU_reflect (x : T.Eˣ) :
    MulAut.conj T.sD (T.inU x) = T.inU (umap T.τ.toAlgHom x) := Units.ext (T.ad_s x)

theorem sign (h : DifferenceClosed T.σ) : ∃ g : T.Eˣ, T.σ g = -(g : T.E) := by
  obtain ⟨g,hg⟩ := h 1 (by decide) (fun _ => 1) 0 (by simp)
  rw [Fin.sum_univ_succ,Fin.sum_univ_one] at hg
  exact ⟨g,eq_neg_of_add_eq_zero_right (by simpa using hg)⟩

theorem minus_conjugate (h : DifferenceClosed T.σ) :
    ∃ g : T.Eˣ, T.u = -(MulAut.conj (T.inU g) T.minus) := by
  obtain ⟨g,hg⟩ := T.sign h
  have he : T.inE g * (T.tD : T.D) = -(T.tD : T.D) * T.inE g := by
    rw [neg_mul,T.exchange,hg,map_neg,neg_mul,neg_neg]
  refine ⟨g,Units.ext ?_⟩
  rw [u_val,Units.val_neg, MulAut.conj_apply,Units.val_mul,Units.val_mul,
    T.inU_val,T.minus_val, mul_sub,mul_one,he, sub_mul,mul_assoc]
  change _ = -(-(T.tD : T.D) * ((T.inU g : T.D) * (↑(T.inU g)⁻¹ : T.D)) -
    (T.inU g : T.D)*(↑(T.inU g)⁻¹ : T.D))
  rw [Units.mul_inv,mul_one,neg_sub,sub_neg_eq_add]

theorem minus_eq (h : DifferenceClosed T.σ) :
    ∃ g : T.Eˣ, T.minus = T.inR (-1) * (T.inU g)⁻¹ * T.u * T.inU g := by
  obtain ⟨g,hg⟩ := T.minus_conjugate h
  have he : T.inR (-1) = -1 := Units.ext (by
    rw [T.inR_val,Units.val_neg,Units.val_one,map_neg,map_one,Units.val_neg,Units.val_one])
  refine ⟨g,?_⟩
  rw [he, hg, MulAut.conj_apply,neg_mul,one_mul,neg_mul_neg,mul_assoc (T.inU g) T.minus,inv_mul_cancel_left,
    inv_mul_cancel_right]

theorem degree_u (h : DifferenceClosed T.σ) : degree T.χ T.u = 1 := by
  obtain ⟨g,hg⟩ := T.minus_eq h
  have hh := T.degree_minus
  rw [hg,degree_mul,degree_mul,degree_mul,degree_inv,T.degree_unit] at hh
  omega

theorem contains_ofR (h : DifferenceClosed T.σ) {H : Subgroup T.Dˣ}
    (hr : ∀ a, T.inR a ∈ H) (hu : T.u ∈ H) {x : T.R} (hx : x ≠ 0) : UnitValue H (T.ofR x) := by
  obtain ⟨g,hg⟩ := T.minus_eq h
  have hm : T.minus ∈ H := by
    rw [hg,← inU_R]
    exact mul_mem (mul_mem (mul_mem (hr _) (inv_mem (hr _))) hu) (hr _)
  have he (a : T.Rˣ) : UnitValue H (T.ofR a) := ⟨_,hr a,rfl⟩
  have hd : UnitValue H (T.ofR T.δ) := ⟨_,hm,rfl⟩
  apply T.factor_induction h (C := fun z => UnitValue H (T.ofR z)) he _ x hx
  intro u y _ hy
  rw [map_mul,map_mul]
  exact ((he u).mul hd).mul hy

theorem whole (h : DifferenceClosed T.σ) {H : Subgroup T.Dˣ}
    (hr : ∀ a, T.inR a ∈ H) (hu : T.u ∈ H) : H = ⊤ := by
  apply top_unique
  intro d _
  obtain ⟨a,b,ha,hb⟩ := T.fractions.represents d
  have hn := Alternating.numerator_ne T.fractions (d := d) ha hb
  have hh := (T.contains_ofR h hr hu ha).inv.mul (T.contains_ofR h hr hu hn)
  rw [← hb,inv_mul_cancel_left₀ ((map_ne_zero_iff T.ofR T.full.injective).mpr ha)] at hh
  exact UnitValue.of_unit.mp hh

theorem generators (h : DifferenceClosed T.σ) :
    Subgroup.closure (insert T.u (Set.range T.inR)) = ⊤ :=
  T.whole h (fun a => Subgroup.subset_closure (Or.inr ⟨a,rfl⟩))
    (Subgroup.subset_closure (Set.mem_insert _ _))

end Twins
end
end FreeCenter
