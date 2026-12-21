module

public import FreeCenter.Recovery.Sources

/-! A shared transcendental commutator in all the pieces of A,
`prop:mobius`. Conjugating [r,c] by y sends it to the free
parameter U times c⁻¹. Thus the proof works for every completed
model with a root. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I)

open scoped commutatorElement

theorem free_parameter (j : ι) :
    Transcendental k ((L.parameters j : L.E) * (L.c : L.E)⁻¹) := by
  let e (_ : Unit) := (j,false)
  have he : Function.Injective e := fun _ _ _ => Subsingleton.elim _ _
  have hf : FreeLetters S.F.e (fun _ : Unit => (S.U j : S.P.E)) := S.free.reindex e he
  have ha := (hf.affine (fun _ => 1) (fun _ => (S.M.c : S.M.E)⁻¹) (fun _ => 0)
    (fun _ => one_ne_zero) (fun _ => inv_ne_zero S.M.c.ne_zero)).transcendental ()
  simp only [map_one,one_mul,map_zero,add_zero] at ha
  have hx := (transcendental_map_iff L.atZero.e).mpr ha
  have hc : L.atZero.e (S.F.e S.M.c) = L.c := congrArg Units.val L.base_c
  rw [map_mul,map_inv₀,map_inv₀,hc] at hx
  exact hx

theorem Root.common {L : Limits I} (F : L.Root) (j : ι) :
    TransUnit k ⁅L.r j,L.c⁆ := by
  have hc : umap L.B₀.inc L.c = F.y^4 := by
    rw [L.B₀.inc_c,← F.square,← pow_mul]
  have he : MulAut.conj F.y (umap L.B₀.inc L.c) = umap L.B₀.inc L.c := by
    rw [hc,map_pow,MulAut.conj_apply,mul_inv_cancel_right]
  have ht : TransUnit k (L.parameters j * L.c⁻¹) := by
    rw [TransUnit,Units.val_mul,Units.val_inv_eq_inv_val]
    exact L.free_parameter j
  have hx : TransUnit k (umap L.B₀.inc (L.parameters j * L.c⁻¹)) :=
    (transcendental_map_iff L.B₀.inc).mpr ht
  have hh : MulAut.conj F.y (umap L.B₀.inc ⁅L.r j,L.c⁆) =
      umap L.B₀.inc (L.parameters j * L.c⁻¹) := by
    rw [commutatorElement_def,← MulAut.conj_apply,← L.beta_eq,map_mul,map_mul,
      map_inv,map_mul,map_inv,F.parameters,he,map_inv]
  have hy := hx.conj F.y⁻¹
  rw [← hh,← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply] at hy
  exact (transcendental_map_iff L.B₀.inc).mp hy

theorem fixed_pair (j : ι) : L.σ (L.r j) = (L.r j : L.E) ∧ L.σ L.c = (L.c : L.E) :=
  ⟨L.fixed_base _,L.sigma_c⟩

end Limits
end
end FreeCenter
