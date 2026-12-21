module

public import FreeCenter.Quotients.CentralTwists
public import Mathlib.GroupTheory.SemidirectProduct

/-! The semidirect product in `cor:B1`(d). The second factor acts
on G via θ. Conjugation of the twists gives its action on the
first factor, including the induced sign on the infinite cyclic
abelianization. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Model

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] (M : Model.{u} k C)


open SemidirectProduct

def twistAction : signedAut M.D →* MulAut kˣ :=
  (MulAut.congr M.twistEquiv.symm).toMonoidHom.comp
    (MulAut.conjNormal.comp (signedAut M.D).subtype)

theorem twistAction_spec (f : signedAut M.D) (a : kˣ) :
    M.centralTwist (M.twistAction f a) = f.val * M.centralTwist a * f.val⁻¹ := by
  change (M.twistEquiv (M.twistEquiv.symm (MulAut.conjNormal f.val
    (M.twistEquiv a)))).val = _
  rw [MulEquiv.apply_symm_apply,MulAut.conjNormal_apply,twistEquiv_val]

def autoMap : kˣ ⋊[M.twistAction] signedAut M.D →* MulAut M.Dˣ :=
  lift M.centralTwist (signedAut M.D).subtype
    (fun f => MonoidHom.ext (fun a => M.twistAction_spec f a))

theorem autoMap_apply (a : kˣ) (f : signedAut M.D) :
    M.autoMap ⟨a,f⟩ = M.centralTwist a * f.val := rfl

theorem autoMap_bijective : Function.Bijective M.autoMap := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    rintro ⟨a,f⟩ he
    rw [M.autoMap_apply] at he
    have hc : restrictDerived M.Dˣ (M.centralTwist a) = 1 :=
      (M.fix_iff _).mpr (M.centralTwist_N a)
    have hh := congrArg (restrictDerived M.Dˣ) he
    rw [map_mul,hc,one_mul,map_one] at hh
    have hf : f = 1 := M.derived_bijective.injective (hh.trans (map_one _).symm)
    subst f
    rw [Subgroup.coe_one,mul_one] at he
    have ha := M.centralTwist_injective (he.trans (map_one _).symm)
    subst a
    rfl
  intro g
  obtain ⟨f,hf⟩ := M.derived_bijective.surjective (restrictDerived M.Dˣ g)
  have he : g*f.val⁻¹ ∈ M.fixedN := by
    rw [fixedN,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
    exact hf.symm
  obtain ⟨a,ha⟩ := M.fixed_twist he
  exact ⟨⟨a,f⟩,by rw [autoMap_apply,ha,inv_mul_cancel_right]⟩

def units_aut : kˣ ⋊[M.twistAction] signedAut M.D ≃* MulAut M.Dˣ :=
  MulEquiv.ofBijective _ M.autoMap_bijective

theorem units_aut_scalar (a : kˣ) (x : M.Dˣ) :
    M.units_aut (inl a) x = x * M.scalar a ^ degree M.fields.χ x := by
  change (M.centralTwist a * (1 : MulAut M.Dˣ)) x = _
  rw [mul_one,centralTwist_apply]

theorem units_aut_theta (f : Orientation M.D M.D) (x : M.Dˣ) :
    M.units_aut (inr (signed f)) x = Orientation.theta f x := by
  change (M.centralTwist 1 * (Orientation.theta f : MulAut M.Dˣ)) x = _
  rw [map_one,one_mul]

/-- Every group automorphism acts by a sign on the degree. -/
theorem degree_auto (f : MulAut M.Dˣ) (x : M.Dˣ) :
    degree M.fields.χ (f x) = degree M.fields.χ x * degree M.fields.χ (f M.fields.minus) := by
  have hh : f (x * (M.fields.minus ^ degree M.fields.χ x)⁻¹) ∈ M.fields.N :=
    (restrictDerived M.Dˣ f ⟨_,M.divide_degree x⟩).prop
  rw [← M.main.kernel,← degree_eq_zero,map_mul,map_inv,map_zpow,degree_mul,
    degree_inv,M.degree_zpow,← sub_eq_add_neg,sub_eq_zero] at hh
  exact hh

theorem degree_sign (f : MulAut M.Dˣ) :
    degree M.fields.χ (f M.fields.minus) = 1 ∨ degree M.fields.χ (f M.fields.minus) = -1 := by
  apply Int.eq_one_or_neg_one_of_mul_eq_one
  exact (M.degree_auto f⁻¹ (f M.fields.minus)).symm.trans (by
    rw [MulAut.inv_apply,MulEquiv.symm_apply_apply,M.fields.degree_minus])

theorem twistAction_value (f : signedAut M.D) (a : kˣ) :
    M.scalar (M.twistAction f a) =
      f.val (M.scalar a) ^ degree M.fields.χ (f.val⁻¹ M.fields.minus) := by
  have he := DFunLike.congr_fun (M.twistAction_spec f a) M.fields.minus
  rw [M.degreeOne,MulAut.mul_apply,MulAut.mul_apply,M.centralTwist_apply,map_mul,
    map_zpow,MulAut.inv_apply,MulEquiv.apply_symm_apply] at he
  exact mul_left_cancel he

end Model
end
end FreeCenter
