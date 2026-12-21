module

public import FreeCenter.UnitGeneration.Word

/-! The integer conjugation identity in `lem:commutant`, line 915,
and the fixed division subring of `aux:module`, lines 840–842.
Here the word "fixed" does not impose commutativity. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w}

namespace Twins

variable (T : Twins.{u} k)

/-- All translates of the odd generator under the distinguished unit. -/
theorem u_zpow_s (j : ℤ) : MulAut.conj (T.u^j) T.sD = T.tD^j * T.sD := by
  have hu : MulAut.conj T.u T.tD = T.tD := T.u_t.mul_inv_cancel
  have rec' (n : ℤ) (h : MulAut.conj (T.u^n) T.sD = T.tD^n * T.sD) :
      MulAut.conj (T.u^(n+1)) T.sD = T.tD^(n+1) * T.sD := by
    rw [add_comm n,zpow_add,zpow_one,map_mul,MulAut.mul_apply,h,map_mul,map_zpow,hu,T.u_s,
      ← mul_assoc,← zpow_add_one,add_comm]
  induction j using Int.induction_on with
  | zero => rw [zpow_zero,zpow_zero,map_one,MulAut.one_apply,one_mul]
  | succ n ih => exact rec' _ ih
  | pred n ih =>
    apply (MulAut.conj T.u).injective
    rw [← MulAut.mul_apply,← map_mul,show T.u * T.u^(-(n : ℤ)-1) = T.u^(-(n : ℤ)) from
      by nth_rw 1 [← zpow_one T.u]; rw [← zpow_add]; congr 1; omega]
    rw [ih,map_mul,map_zpow,hu,T.u_s,← mul_assoc,← zpow_add_one,sub_add_cancel]

end Twins

namespace Limits

variable {S : Start.{u,v,w} k ι} {I : IntervalChain S} {L : Limits I}

/-- The two indexed parameters would coincide if U were c. -/
theorem parameters_ne (L : Limits I) (j : ι) : L.parameters j ≠ L.c := by
  intro he
  have hj : S.U j = S.P.c := umap_injective L.atZero.e (he.trans L.atZero.square.symm)
  have hc : S.P.inverse (S.U j) = S.U j := by
    rw [hj]
    simpa only [S.P.reflect_c] using S.P.inverse_reflect S.P.c
  have hf := S.free.distinct.1 (a₁ := (j,true)) (a₂ := (j,false)) (congrArg Units.val hc)
  exact (by decide : true ≠ false) (congrArg Prod.snd hf)

theorem Root.noncommute (F : L.Root) (j : ι) : ¬ Commute (L.r j) L.c := by
  intro h
  have he := F.parameters j
  have hb : L.beta j = L.c := (L.beta_eq j).trans h.mul_inv_cancel
  rw [hb] at he
  have hc : umap L.B₀.inc L.c = (F.y^2)^2 := by rw [F.square]; exact L.B₀.inc_c
  have hm : Commute F.y (umap L.B₀.inc L.c) := by
    rw [hc]
    exact ((Commute.refl _).pow_right _).pow_right _
  exact L.parameters_ne j (umap_injective _ (he.symm.trans hm.mul_inv_cancel))

/-- The fixed division subring already contains noncommuting r and c,
so line 842 cannot require a commutative field of constants. -/
theorem Root.fixed_noncommutative (F : L.Root) (j : ι) :
    ∃ x y : L.twins.fixedField, x*y ≠ y*x := by
  refine ⟨⟨L.r j,L.fixed_base (S.r j)⟩,⟨L.c,L.sigma_c⟩,?_⟩
  intro h
  exact F.noncommute j (Units.ext (congrArg Subtype.val h))

end Limits
end
end FreeCenter
