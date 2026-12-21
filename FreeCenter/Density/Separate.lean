module

public import FreeCenter.Density.Mutual

/-! Step 3 of `thm:dense`. A mutual commutator separates the
chosen nonscalar ratio. The second conjugacy class is the translate
of the first by the ambient unit z⁻¹. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {G : Type*} [Group G]


def restrictConj (N : Subgroup G) [N.Normal] (z : G) : N →* N :=
  ((MulAut.conj z).toMonoidHom.comp N.subtype).codRestrict N
    (fun x => Subgroup.Normal.conj_mem _ x.prop _)

variable {N : Subgroup G} [N.Normal]

theorem restrictConj_val (z : G) (x : N) :
    (restrictConj N z x : G) = MulAut.conj z (x : G) := rfl

theorem restrictConj_cancel (z : G) (x : N) :
    restrictConj N z (restrictConj N z⁻¹ x) = x := by
  apply Subtype.ext
  rw [restrictConj_val,restrictConj_val,← MulAut.mul_apply,← map_mul,mul_inv_cancel,
    map_one,MulAut.one_apply]

theorem nonscalar_conj {D : Type*} [DivisionRing D] {k : Type*} [Field k] [Algebra k D]
    {g : Dˣ} (hg : g ∉ Scalars k D) (z : Dˣ) : MulAut.conj z g ∉ Scalars k D := by
  intro he
  have hh : (MulAut.conj z g : Dˣ) ∈ Scalars k D := he
  obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp
    (show (↑(MulAut.conj z g) : D) ∈ (algebraMap k D).fieldRange from hh)
  have hc : MulAut.conj z g = g := by
    have := (ad_eq_iff z (g : D) (algebraMap k D a)).mp (by rw [ad_unit,ha])
    rw [Algebra.commutes] at this
    exact Units.ext (ha.symm.trans (mul_left_cancel₀ z.ne_zero this).symm)
  exact hg (hc ▸ he)

namespace Limits

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}
    (L : Limits I) [Nonempty ι]

open Twins Plane

theorem separating {g f : L.twins.N} (hg : g.val ∉ Scalars k L.twins.D)
    (hf : f.val ∉ Scalars k L.twins.D) {a : L.twins.Dˣ} (ha : a ∉ Scalars k L.twins.D) :
    ∃ p q : L.twins.N, ¬ Commute a (⁅MulAut.conj p g,MulAut.conj q f⁆ : L.twins.N).val := by
  by_contra! h
  have he {t : L.twins.N} (ht : t.val ∉ Scalars k L.twins.D) :
      ¬Scalar (L.twins.toH t).val.val := fun e => ht ((L.matrix_scalar_iff t.val).mp e)
  have hc (x : L.twins.H) : Commute (L.twins.matrixUnits a) x.val := by
    refine L.twins.mutual_centralizer L.rich (he hg) (he hf) ?_ x
    intro p q
    have hh := (h p q).map L.twins.matrixUnits
    change Commute (L.twins.matrixUnits a)
      (L.twins.toH ⁅MulAut.conj p g,MulAut.conj q f⁆).val at hh
    simp only [map_commutatorElement,MulAut.conj_apply,map_mul,map_inv] at hh
    exact hh
  obtain ⟨b,hb⟩ := L.centralizer_H (A := L.twins.matrix a)
    (fun x hx => (hc ⟨x,hx⟩).map (Units.coeHom _))
  exact ha (RingHom.mem_fieldRange.mpr ⟨b,L.twins.matrix_injective hb.symm⟩)

theorem translated_separating {g : L.twins.N} (hg : g.val ∉ Scalars k L.twins.D)
    (z : L.twins.Dˣ) {x : L.twins.N} (hx : x.val⁻¹*z ∉ Scalars k L.twins.D) :
    ∃ p q : L.twins.N, ¬ Commute (x.val⁻¹*z)
      (⁅MulAut.conj p g,MulAut.conj q (restrictConj L.twins.N z⁻¹ g)⁆ : L.twins.N).val :=
  L.separating hg (nonscalar_conj hg z⁻¹) hx

end Limits
end
end FreeCenter
