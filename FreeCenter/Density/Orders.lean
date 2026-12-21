module

public import FreeCenter.Density.Double

/-! Obtain each desired order in the lower transvection parameter,
and then move between any two parameters of that order. See
`lem:four`, lines 1321–1326. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Series Plane Filter Topology

open scoped commutatorElement

theorem leading_choice (h : T.Rich) (d : T.E) :
    ∃ f : T.E, (↑T.c⁻¹ : T.E) * (f*d) - f ≠ 0 := by
  by_contra! hh
  have he (f) : f*d = T.c * f := by
    have := congrArg (fun z : T.E => (T.c : T.E) * z) (sub_eq_zero.mp (hh f))
    simpa only [Units.mul_inv_cancel_left] using this
  have hd : d = T.c := by simpa using he 1
  apply transcendental_not_scalar h.trans
  rw [← h.ecE.center,mem_ringCenter]
  intro f
  simpa only [hd] using he f

theorem conj_order_zero (p : T.Seriesˣ) :
    ord ((MulAut.conj p (T.constUnit T.c)⁻¹ : T.Seriesˣ) : T.Series) = 0 := by
  rw [MulAut.conj_apply,Units.val_mul,ord_mul (Units.ne_zero _) (Units.ne_zero _),
    Units.val_mul,ord_mul p.ne_zero (Units.ne_zero _),Units.val_inv_eq_inv_val,
    ord_inv (Units.ne_zero _),T.constUnit_order,Units.val_inv_eq_inv_val,ord_inv p.ne_zero]
  omega

theorem parameter (h : T.Rich) (p : T.Seriesˣ) (n : ℤ) :
    ∃ b : T.Series, let z :=
      (↑(T.constUnit T.c)⁻¹ : T.Series)*b*(MulAut.conj p (T.constUnit T.c)⁻¹ : T.Seriesˣ) - b
      z ≠ 0 ∧ ord z = n := by
  let r : T.Series := MulAut.conj p (T.constUnit T.c)⁻¹
  have hr : AtLeast 0 r := (T.conj_order_zero p) ▸ ord_bound _
  obtain ⟨f,hf⟩ := T.leading_choice h ((T.σ ^ n) (coeff T r 0))
  let b := single T n f
  let a := (↑T.c⁻¹ : T.E)
  have he : (↑(T.constUnit T.c)⁻¹ : T.Series) = constant T a := by
    rw [Units.val_inv_eq_inv_val,constUnit_val,← map_inv₀,← Units.val_inv_eq_inv_val]
  have hb : AtLeast n b := single_bound T n f
  have hz : AtLeast n (constant T a*b*r-b) := by
    apply AtLeast.sub _ hb
    exact (((single_bound T 0 a).mul hb).mul hr).mono (by omega)
  have hn : coeff T (constant T a*b*r-b) n ≠ 0 := by
    rw [coeff_sub,mul_assoc,const_mul,show b = _ from rfl,coeff_single_mul,coeff_single,
      sub_self,ite_eq_left rfl]
    exact hf
  refine ⟨b,?_⟩
  rw [he]
  exact ⟨fun h => hn (h ▸ coeff_zero ..),hz.eq_ord hn⟩

theorem equal_order {x y : T.Series} (hx : x ≠ 0) (hy : y ≠ 0) (he : ord x = ord y) :
    ∃ u ∈ T.H, MulAut.conj u (low y) = low x := by
  let a := Units.mk0 _ hx * (Units.mk0 _ hy)⁻¹
  refine ⟨diag 1 a,T.diag_mem ?_,?_⟩
  · rw [Units.val_one,ord_one,zero_add,show a = _ from rfl,Units.val_mul,
      Units.val_inv_eq_inv_val,Units.val_mk0,Units.val_mk0,
      ord_mul hx (inv_ne_zero hy),ord_inv hy,he,add_neg_cancel]
  rw [diag_low,inv_one,Units.val_one,mul_one,show a = _ from rfl,Units.val_mul,
    Units.val_inv_eq_inv_val,Units.val_mk0,Units.val_mk0,inv_mul_cancel_right₀ hy]

theorem four_lower (h : T.Rich) {g : T.MatUnits} {p q : T.Series}
    (hg : g.val = !![0,p;1,q]) (x : T.Series) : ByFour T.H g (low x) := by
  by_cases hx : x = 0
  · rw [hx,low_zero]; exact .one _ _
  let a := Units.mk0 p (companion_unit hg)
  obtain ⟨b,hb,ho⟩ := T.parameter h a (ord x)
  obtain ⟨u,hu,he⟩ := T.equal_order hx hb ho.symm
  have hd : diag 1 (T.constUnit T.c) ∈ T.H :=
    T.diag_mem (by rw [Units.val_one,ord_one,T.constUnit_order,add_zero])
  have hw := ByFour.double g hd (T.low_mem b)
  rw [double_comm (p := a) hg] at hw
  rw [← he]
  exact hw.conj _ hu

theorem four_transvections (h : T.Rich) {g x : T.MatUnits} (hg : ¬Scalar g.val)
    (hx : Transvection x) : ByFour T.H g x := by
  obtain ⟨v,p,q,hv⟩ := companion hg
  rw [sim_unit] at hv
  apply ByFour.of_change v
  obtain ⟨u,hu,b,hb⟩ := T.transvection_basis (hx.conj v)
  have h₀ := (T.four_lower h hv b).conj u⁻¹ (inv_mem hu)
  rwa [← hb,← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply] at h₀

end Twins
end
end FreeCenter
