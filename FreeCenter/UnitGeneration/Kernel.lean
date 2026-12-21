module

public import FreeCenter.UnitGeneration.Pieces

/-! The two descriptions of the kernel of χ in `lem:commutant`,
lines 904–916. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

theorem kernel_of_conjugates {G : Type*} [Group G] {χ : G →* Multiplicative ℤ}
    {u : G} (hu : degree χ u = 1) {X : Set G} (hg : Subgroup.closure (insert u X) = ⊤)
    (hx : X ⊆ χ.ker) {H : Subgroup G} (hs : X ⊆ H)
    (hp : ∀ x ∈ H, MulAut.conj u x ∈ H) (hn : ∀ x ∈ H, MulAut.conj u⁻¹ x ∈ H) :
    χ.ker ≤ H := by
  have hm : u ∈ Subgroup.normalizer (H : Set G) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    refine ⟨hp x,fun h => ?_⟩
    have := hn _ h
    simpa only [MulAut.conj_apply,inv_inv,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using this
  have hc (i : ℤ) (x : G) (h : x ∈ H) : u^i*x*(u^i)⁻¹ ∈ H :=
    (Subgroup.mem_normalizer_iff.mp (zpow_mem hm i) _).mp h
  have h (x : G) : x * u ^ (-degree χ x) ∈ H := by
    have ht : x ∈ Subgroup.closure (insert u X) := hg.symm ▸ Subgroup.mem_top x
    induction ht using Subgroup.closure_induction with
    | mem a ha =>
      rcases ha with rfl | ha
      · rw [hu,zpow_neg_one,mul_inv_cancel]; exact one_mem _
      · rw [(degree_eq_zero χ).mpr (hx ha),neg_zero,zpow_zero,mul_one]; exact hs ha
    | one => simp
    | mul a b _ _ ha hb =>
      have he := mul_mem ha (hc (degree χ a) _ hb)
      rw [degree_mul, show -(degree χ a + degree χ b) = -degree χ b + -degree χ a by omega,
        zpow_add]
      simpa only [zpow_neg,mul_assoc,inv_mul_cancel_left] using he
    | inv a _ ha =>
      have he := hc (-degree χ a) _ (inv_mem ha)
      rw [degree_inv,neg_neg]
      simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel,inv_mul_cancel,one_mul,zpow_neg,inv_inv] using he
  intro x hx'
  simpa only [(degree_eq_zero χ).mpr hx',neg_zero,zpow_zero,mul_one] using h x

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)

def uE : T.Eˣ →* T.Dˣ := (MulAut.conj T.u).toMonoidHom.comp T.inU
def uR : T.Rˣ →* T.Dˣ := (MulAut.conj T.u).toMonoidHom.comp T.inR

def pieces := Subgroup.closure (Set.range T.Aunits ∪ Set.range T.Bunits ∪ Set.range T.uE)

theorem piece_A (x) : T.Aunits x ∈ T.pieces :=
  Subgroup.subset_closure (Or.inl (Or.inl ⟨_,rfl⟩))
theorem piece_B (x) : T.Bunits x ∈ T.pieces :=
  Subgroup.subset_closure (Or.inl (Or.inr ⟨_,rfl⟩))
theorem piece_uE (x) : MulAut.conj T.u (T.inU x) ∈ T.pieces :=
  Subgroup.subset_closure (Or.inr ⟨x,rfl⟩)
theorem piece_R (x) : T.inR x ∈ T.pieces := T.contain_R T.piece_A T.piece_B _
theorem piece_E (x) : T.inU x ∈ T.pieces := T.piece_R (T.j x)

theorem piece_prev (x) : MulAut.conj T.u⁻¹ (T.inU x) ∈ T.pieces := by
  obtain ⟨a,rfl⟩ := T.backward_onto x
  by_cases ha : (a : T.E) = T.σ a
  · have hb : T.backward a = a⁻¹ := congrArg Inv.inv (Units.ext ha.symm)
    rw [hb,map_inv T.inU,MulAut.conj_apply,((T.adjacent_fixed a ha).inv_left.inv_right).mul_inv_cancel]
    exact inv_mem (T.piece_E _)
  obtain ⟨b,c,h⟩ := T.adjacent_unit a ha
  have he := T.piece_uE a
  rw [h] at he
  exact (T.pieces.mul_mem_cancel_left (T.piece_E b)).mp
    ((T.pieces.mul_mem_cancel_right (T.piece_E c)).mp he)

theorem piece_next (x) : MulAut.conj T.u (T.uE x) ∈ T.pieces := by
  change MulAut.conj T.u (MulAut.conj T.u (T.inU x)) ∈ _
  by_cases ha : (x : T.E) = T.σ x
  · have he : MulAut.conj T.u (T.inU x) = T.inU x := (T.adjacent_fixed x ha).mul_inv_cancel
    rw [he]; exact T.piece_uE _
  obtain ⟨b,c,h⟩ := T.adjacent_unit x ha
  rw [h,map_mul,map_mul,← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply]
  exact mul_mem (mul_mem (T.piece_uE _) (T.piece_E _)) (T.piece_uE _)

theorem pieces_stable (h : T.Rich) (x) (hx : x ∈ T.pieces) :
    MulAut.conj T.u x ∈ T.pieces := by
  have hr := T.conjugate_R h T.piece_R T.piece_uE
  suffices hh : T.pieces ≤ T.pieces.comap (MulAut.conj T.u).toMonoidHom from hh hx
  apply (Subgroup.closure_le _).mpr
  rintro _ ((⟨a,rfl⟩ | ⟨b,rfl⟩) | ⟨a,rfl⟩)
  · exact hr (T.j₀ a)
  · exact hr (T.j₁ b)
  · exact T.piece_next a

theorem pieces_stable_inv (h : T.Rich) (x) (hx : x ∈ T.pieces) :
    MulAut.conj T.u⁻¹ x ∈ T.pieces := by
  have hr := T.inverse_R h T.piece_R T.piece_prev
  suffices hh : T.pieces ≤ T.pieces.comap (MulAut.conj T.u⁻¹).toMonoidHom from hh hx
  apply (Subgroup.closure_le _).mpr
  rintro _ ((⟨a,rfl⟩ | ⟨b,rfl⟩) | ⟨a,rfl⟩)
  · exact hr (T.j₀ a)
  · exact hr (T.j₁ b)
  · change MulAut.conj T.u⁻¹ (MulAut.conj T.u (T.inU a)) ∈ T.pieces
    rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply]
    exact T.piece_E _

theorem R_ker (a) : T.inR a ∈ T.χ.ker := (degree_eq_zero _).mp (T.degree_unit a)

theorem pieces_ker : T.pieces ≤ T.χ.ker := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ((⟨a,rfl⟩ | ⟨b,rfl⟩) | ⟨a,rfl⟩)
  · exact T.R_ker (T.j₀ a)
  · exact T.R_ker (T.j₁ b)
  · exact Subgroup.Normal.conj_mem _ (T.R_ker (T.j a)) T.u

theorem ker_pieces (h : T.Rich) : T.χ.ker = T.pieces :=
  le_antisymm (kernel_of_conjugates (T.degree_u h.diff) (T.generators h.diff)
    (Set.range_subset_iff.mpr T.R_ker) (Set.range_subset_iff.mpr T.piece_R)
    (T.pieces_stable h) (T.pieces_stable_inv h)) T.pieces_ker

theorem ker_two (h : T.Rich) :
    T.χ.ker = Subgroup.closure (Set.range T.inR ∪ Set.range T.uR) := by
  apply le_antisymm
  · rw [T.ker_pieces h]
    apply (Subgroup.closure_le _).mpr
    rintro _ ((⟨a,rfl⟩ | ⟨b,rfl⟩) | ⟨a,rfl⟩)
    · exact Subgroup.subset_closure (Or.inl ⟨T.j₀ a,rfl⟩)
    · exact Subgroup.subset_closure (Or.inl ⟨T.j₁ b,rfl⟩)
    · exact Subgroup.subset_closure (Or.inr ⟨T.j a,rfl⟩)
  · apply (Subgroup.closure_le _).mpr
    rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩)
    · exact T.R_ker a
    · exact Subgroup.Normal.conj_mem _ (T.R_ker a) T.u

end Twins
end
end FreeCenter
