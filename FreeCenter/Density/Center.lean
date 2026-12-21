module

public import FreeCenter.Density.Orders

/-! The two scalar tests needed in `lem:four` and `thm:dense`.
The center of the series ring is computed by the same coefficient
argument as in `prop:dc`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Series Plane Filter Topology

def seriesBase : k →+* T.Series := (constant T).comp (algebraMap k T.E)

theorem scalar_series (a : k) : T.seriesBase a ∈ ringCenter T.Series := by
  apply mem_ringCenter.mpr
  intro y
  apply Series.ext
  intro n
  rw [seriesBase,RingHom.comp_apply,mul_const,const_mul,AlgEquiv.commutes,Algebra.commutes]

theorem matrix_scalar (a : k) : T.matrix (algebraMap k T.D a) =
    !![T.seriesBase a,0;0,T.seriesBase a] := by
  have he : algebraMap k T.D a = (T.baseQ (algebraMap k T.E a) : T.D) :=
    (T.inE.commutes a).symm
  rw [he,T.matrix_Q,T.τQ_base,AlgEquiv.commutes,embed_base]
  rfl

theorem scalar_matrix (a : k) : Scalar (T.matrix (algebraMap k T.D a)) := by
  rw [matrix_scalar]
  exact scalar_diag (mem_ringCenter.mp (T.scalar_series a))

end Twins

namespace Plane
variable {F : Type*} [DivisionRing F]

theorem scalar_of_low_up {A : Mat F}
    (hl : ∀ x, Commute A (low x).val) (hu : Commute A (up 1).val) : Scalar A := by
  have ha (x : F) : A 1 1*x = x*A 0 0 := by
    have := congrArg (fun m : Mat F => m 1 0) (hl x).eq
    simp [low_val,Matrix.mul_apply,Fin.sum_univ_two] at this
    exact add_left_cancel (this.trans (add_comm _ _))
  have hb : A 0 1 = 0 := by
    have := congrArg (fun m : Mat F => m 0 0) (hl 1).eq
    simpa [low_val,Matrix.mul_apply,Fin.sum_univ_two] using this
  have hc : A 1 0 = 0 := by
    have := congrArg (fun m : Mat F => m 1 1) hu.eq
    simpa [up_val,Matrix.mul_apply,Fin.sum_univ_two] using this
  have hd : A 1 1 = A 0 0 := by simpa using ha 1
  have he : Scalar !![A 0 0,0;0,A 0 0] :=
    scalar_diag (fun x => (ha x).symm.trans (by rw [hd]))
  exact (Matrix.eta_fin_two A).trans (by rw [hb,hc,hd]) |>.symm ▸ he

theorem scalar_closed [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F] : IsClosed {A : Mat F | Scalar A} := by
  simp only [Scalar,Set.ofPred_forall]
  exact isClosed_iInter (fun B => isClosed_eq (continuous_id.mul (continuous_const (y := B)))
    (continuous_const.mul continuous_id))

end Plane

namespace Limits

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}
    (L : Limits I) [Nonempty ι]

open Twins Twins.Series Plane

theorem series_center : ringCenter L.twins.Series = L.twins.seriesBase.fieldRange := by
  apply le_antisymm
  · intro x hx
    let g (n) := coeff L.twins x n
    have he (n : ℤ) (a : L.E) : a*g n = g n * (L.σ^n) a := by
      have h := congrArg (fun z => coeff L.twins z n)
        (mem_ringCenter.mp hx (Twins.Series.constant L.twins a))
      rwa [const_mul,mul_const] at h
    have hz (n) (hn : g n ≠ 0) : n = 0 :=
      L.no_translation Set.finite_empty n (Units.mk0 _ hn)
        (fun a _ => (ad_eq_iff ..).mpr (he n a).symm)
    have hc : g 0 ∈ ringCenter L.E := mem_ringCenter.mpr (fun a => by
      simpa only [zpow_zero,AlgEquiv.one_apply] using he 0 a)
    rw [L.rich.ecE.center] at hc
    obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp hc
    apply RingHom.mem_fieldRange.mpr
    refine ⟨a,Series.ext _ ?_⟩
    intro n
    rw [seriesBase,RingHom.comp_apply,coeff_const]
    split
    · subst n; exact ha
    next hn => exact (Classical.byContradiction fun h => hn (hz n h) : g n = 0).symm
  · rintro _ ⟨a,rfl⟩
    exact L.twins.scalar_series _

theorem matrix_scalar_iff (x : L.twins.D) :
    Scalar (L.twins.matrix x) ↔ x ∈ (algebraMap k L.twins.D).fieldRange := by
  constructor
  · intro he
    rw [← L.center,mem_ringCenter]
    intro b
    apply L.twins.matrix_injective
    rw [map_mul,map_mul]
    exact (he _).symm
  · rintro ⟨a,rfl⟩
    exact L.twins.scalar_matrix a

theorem centralizer_H {A : Mat L.twins.Series}
    (h : ∀ g ∈ L.twins.H, Commute A g.val) :
    ∃ a : k, A = L.twins.matrix (algebraMap k L.twins.D a) := by
  obtain ⟨x,he,hx⟩ := central_shape
    (scalar_of_low_up (A := A) (fun u => h _ (L.twins.low_mem u)) (h _ (L.twins.up_mem 1)))
  have hs := mem_ringCenter.mpr hx
  rw [L.series_center] at hs
  obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp hs
  exact ⟨a,by rw [he,matrix_scalar,ha]⟩

end Limits
end
end FreeCenter
