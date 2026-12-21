module

public import FreeCenter.Recovery.Common

/-! The specific commutator of a single original letter with c at
lines 1621–1624 of `prop:mobius`. This calculation works regardless
of the orbit of the chosen letter in the alphabet. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Initial


open SkewGroup FreeAction
open scoped commutatorElement

attribute [local instance] onRows onFirst onLetters onLetters_comm

variable {k C G α : Type*} [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α] (T : Tower (rho k C G α))

theorem commutator_shift (v : FreeGroup α) :
    ⁅r T 0 v,T.c⁆ = r T 0 v * (r T 2 v)⁻¹ := by
  have he : MulAut.conj T.c (r T 0 v) = r T 2 v := by
    rw [Tower.c,pow_two,map_mul,MulAut.mul_apply,s_r,s_r]; rfl
  rw [← he,MulAut.conj_apply,commutatorElement_def,mul_inv_rev,mul_inv_rev,inv_inv]
  simp only [mul_assoc]

theorem basis_letter (e : α) : TransUnit k ⁅r T 0 (FreeGroup.of e),T.c⁆ := by
  let v : FreeGroup (Row α) := FreeGroup.of (0,e) * (FreeGroup.of (2,e))⁻¹
  have hv : v ≠ 1 := by
    intro he
    have hh := FreeGroup.of_injective (mul_inv_eq_one.mp he)
    exact (by decide : (0 : ℤ) ≠ 2) (congrArg Prod.fst hh)
  have h : FreeLetters (freeCoeff k C (Rows α)) (fun p : Row α => (rUnit k C p : Both k C α)) :=
    (freeVar_free k C (Rows α)).reindex Sum.inl Sum.inl_injective
  have hh := (transcendental_map_iff (bothMap T)).mpr
    (FreeLetters.word_transcendental (x := rUnit k C) h hv)
  rw [commutator_shift,TransUnit]
  simp only [v,map_mul,map_inv,FreeGroup.lift_apply_of,Units.val_mul,
    Units.val_inv_eq_inv_val,map_inv₀] at hh
  simp only [r,mapUnits,MonoidHom.comp_apply,FreeGroup.lift_apply_of,
    Units.val_mul,Units.val_inv_eq_inv_val,Units.coe_map]
  exact hh

theorem basis_commutator (e : α) :
    TransUnit k ⁅R0 T (FreeGroup.of e),(emptyPiece T).c⁆ := by
  apply (transcendental_map_iff (coeff T)).mp
  rw [← umap_val,map_commutatorElement,R0_eq,c0_eq]
  exact basis_letter T e

/-- All words in the original coefficient field are shift-fixed in
the limit. The following supplies the literal choices from line 1622. -/
theorem shared_basis {ι : Type*} (v : ι → FreeGroup α) (h : Representatives G v)
    {Q : Piece k} (f : (point T).Arrow Q) {I : IntervalChain ((start T v h).extend f)}
    (L : Limits I) (e : α) :
    let x := umap L.base (R0 T (FreeGroup.of e))
    L.σ x = (x : L.E) ∧ L.σ L.c = (L.c : L.E) ∧ TransUnit k ⁅x,L.c⁆ := by
  refine ⟨L.fixed_base _,L.sigma_c,?_⟩
  let j : (emptyPiece T).E →ₐ[k] L.E := L.base
  have ht := (transcendental_map_iff j).mpr (basis_commutator T e)
  change TransUnit k (umap j ⁅R0 T (FreeGroup.of e),(emptyPiece T).c⁆) at ht
  rw [map_commutatorElement] at ht
  have hc : umap j (emptyPiece T).c = L.c := L.base_c
  rw [hc] at ht
  exact ht

end Initial
end
end FreeCenter
