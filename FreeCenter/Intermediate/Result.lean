module

public import FreeCenter.Intermediate.Automorphisms

/-! All parts of Theorem 4 (`thm:fields`), with the indicated
ambient subrings, intermediate division rings and sign changes. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


@[instance_reducible] def scalarsE : Module T.E T.D :=
  Module.compHom T.D T.inE.toRingHom

/-- Precisely the direct sum in line 1112. -/
theorem ring_span (H : Subgroup Dih) :
    let _ := T.scalarsE
    LinearIndependent T.E (fun g : Dih => (T.v g : T.D)) ∧
    ∀ x, x ∈ T.crossed.ring H ↔
      x ∈ Submodule.span T.E ((fun g => (T.v g : T.D)) '' (H : Set Dih)) := by
  let _ := T.scalarsE
  constructor
  · apply linearIndependent_iff'.mpr
    exact T.direct_sum
  intro x
  constructor
  · intro hx
    change x ∈ T.crossed.part T.crossed.K H at hx
    induction hx using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨g,hg,_,⟨c,rfl⟩,rfl⟩ := ha
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨g,hg,rfl⟩)
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | neg x _ hx => exact neg_mem hx
  · intro hx
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨g,hg,rfl⟩ := ha
      exact T.crossed.mem_v hg
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul a b _ hb =>
      exact (T.crossed.ring H).mul_mem (T.crossed.base_ring H (range_self T.inE a)) hb

theorem field_fractions (H : Subgroup Dih) (x : T.D) :
    x ∈ T.crossed.field H ↔
      ∃ a ∈ T.crossed.ring H, ∃ b ∈ T.crossed.ring H, b ≠ 0 ∧ x = a*b⁻¹ := by
  constructor
  · intro hx
    obtain ⟨b,hb,hn,ha⟩ := T.crossed.fractions T.separated T.fraction_presentation hx
    exact ⟨_,ha,_,hb,hn,(mul_inv_cancel_right₀ hn x).symm⟩
  · rintro ⟨a,ha,b,hb,_,rfl⟩
    exact mul_mem (Subfield.subset_closure ha) (inv_mem (Subfield.subset_closure hb))

theorem extension_coordinates (p : ℕ) (j : ℤ) (x : T.D) :
    x ∈ T.extension p j ↔ ∃! q : T.rotationField p × T.rotationField p,
      q.1.val + q.2.val * (↑(T.tD^j * T.sD) : T.D) = x := T.reflected_coordinates p j x

end Twins

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I) [Nonempty ι]

theorem fields :
    (∃ e : Subgroup Dih ≃o L.twins.Intermediate,
      (∀ H, (e H).val = L.twins.crossed.field H) ∧
      ∀ P g, g ∈ e.symm P ↔ (L.twins.v g : L.twins.D) ∈ P.val) ∧
    (∀ P : L.twins.Intermediate, (P.val ≠ L.twins.Esub ∧ L.twins.finiteOver P) ↔
      ∃ j, P.val = L.twins.extension 0 j) ∧
    (∀ P : L.twins.Intermediate, IsCoatom P ↔ P.val = L.twins.Q ∨ ∃ p : ℕ, p.Prime ∧
      ∃ j : ℤ, 0 ≤ j ∧ j < p ∧ P.val = L.twins.extension p j) ∧
    Nonempty (L.twins.fixing ≃* (Signs k × Signs k)) ∧
    (CharP k 2 → Subsingleton L.twins.fixing) :=
  ⟨⟨L.correspondence,fun _ => rfl,fun _ _ => Iff.rfl⟩,L.finite_iff,L.maximal_iff,
    ⟨L.signs.symm⟩,fun _ => L.trivial_signs⟩

end Limits
end
end FreeCenter
