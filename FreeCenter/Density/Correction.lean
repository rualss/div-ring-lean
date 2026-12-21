module

public import FreeCenter.Density.Perturb

/-! Steps 1–2 of `thm:dense`, including both open conditions and
the exclusion of nonzero nilpotents in D. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Series Plane Filter Topology

def good (z : T.Dˣ) : Set T.MatUnits :=
  {x | T.matrix z + x.val ∈ Units.val '' (T.H : Set T.MatUnits) ∧
    ¬Scalar (x⁻¹ * T.matrixUnits z).val}

theorem good_open (z : T.Dˣ) : IsOpen (T.good z) := by
  have ha := open_val.isOpenMap _ T.open_H
  have hc : Continuous (fun x : T.MatUnits => (x⁻¹ * T.matrixUnits z).val) :=
    Units.continuous_val.comp (continuous_inv.mul continuous_const)
  exact (ha.preimage (continuous_const.add Units.continuous_val)).inter
    (scalar_closed.isOpen_compl.preimage hc)

theorem no_transvection {x : T.MatUnits} (hx : Transvection x) {a : T.D}
    (ha : x.val = T.matrix a) : x = 1 := by
  have he : T.matrix ((a-1)^2) = T.matrix 0 := by
    rw [map_pow,map_sub,map_one,← ha,hx,map_zero]
  have h := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (T.matrix_injective he))
  exact Units.ext (by rw [ha,h,map_one]; rfl)

theorem pullback_H (h : T.Rich) {a : T.D} (ha : T.matrix a ∈ Units.val '' (T.H : Set T.MatUnits)) :
    ∃ b : T.N, (b.val : T.D) = a := by
  obtain ⟨x,hx,he⟩ := ha
  have hn : a ≠ 0 := fun h => x.ne_zero (he.trans (by rw [h,map_zero]))
  have hf : T.matrixUnits (Units.mk0 a hn) = x := Units.ext he.symm
  exact ⟨⟨Units.mk0 a hn,(T.in_H_iff h _).mp (hf.symm ▸ hx)⟩,rfl⟩

end Twins

namespace Limits

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}
    (L : Limits I) [Nonempty ι]

open Twins Plane

theorem good_transvection (z : L.twins.Dˣ) (hz : (z : L.twins.D) ≠ -1) :
    ∃ x ∈ L.twins.good z, Transvection x := by
  obtain ⟨x,B,hx,hn,hB,he⟩ := L.twins.perturb L.rich z hz (L.matrix_scalar_iff _).mp
  refine ⟨x,⟨⟨B,hB,he⟩,?_⟩,hx⟩
  intro hc
  obtain ⟨a,ha⟩ := L.centralizer_H (A := (x⁻¹ * L.twins.matrixUnits z).val) (fun u _ => hc u.val)
  let d := algebraMap k L.twins.D a
  have hd : d ≠ 0 := fun h => (x⁻¹ * L.twins.matrixUnits z).ne_zero
    (ha.trans (show L.twins.matrix d = 0 by rw [h,map_zero]))
  have hh : x⁻¹ * L.twins.matrixUnits z = L.twins.matrixUnits (Units.mk0 d hd) :=
    Units.ext ha
  rw [inv_mul_eq_iff_eq_mul,← mul_inv_eq_iff_eq_mul,← map_inv,← map_mul] at hh
  exact hn (L.twins.no_transvection hx (congrArg Units.val hh.symm))

theorem correction {g : L.twins.N} (hg : g.val ∉ Scalars k L.twins.D)
    (z : L.twins.Dˣ) (hz : (z : L.twins.D) ≠ -1) :
    ∃ (p q r s y : L.twins.N), let x := four g p q r s
      (y.val : L.twins.D) = (x.val : L.twins.D) + z ∧
        x.val⁻¹ * z ∉ Scalars k L.twins.D := by
  obtain ⟨X,hX,ht⟩ := L.good_transvection z hz
  have hn : ¬Scalar (L.twins.matrixN g).val := fun he =>
    hg ((L.matrix_scalar_iff g.val).mp he)
  obtain ⟨p,q,r,s,h₁,h₂⟩ := L.twins.four_approx L.rich hn ht (L.twins.good_open z) hX
  let x := four g p q r s
  obtain ⟨y,hy⟩ := L.twins.pullback_H L.rich (a := (x.val : L.twins.D)+z)
    (by rw [map_add,add_comm]; exact h₁)
  refine ⟨p,q,r,s,y,hy,?_⟩
  intro hc
  apply h₂
  rw [matrixN_val,← map_inv,← map_mul]
  exact (L.matrix_scalar_iff _).mpr hc

end Limits
end
end FreeCenter
