module

public import FreeCenter.Quotients.DerivedAut

/-! Explicit central automorphisms and the kernel of restriction
to N in `cor:B1`(d). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open Multiplicative

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C]


def restrictDerived (G : Type*) [Group G] : MulAut G →* MulAut (commutator G) where
  toFun := Graph.derived
  map_one' := MulEquiv.ext (fun _ => Subtype.ext rfl)
  map_mul' _ _ := MulEquiv.ext (fun _ => Subtype.ext rfl)

theorem restrictDerived_val {G : Type*} [Group G] (g : MulAut G) (x : commutator G) :
    (restrictDerived G g x).val = g x.val := rfl

namespace Model

variable (M : Model.{u} k C)

def scalar : kˣ →* M.Dˣ := umap (Algebra.ofId k M.D)

theorem scalar_inj : Function.Injective M.scalar := umap_injective _
theorem scalar_range : M.scalar.range = Subgroup.center M.Dˣ :=
  ((FreeCenter.scalar_range k M.D).symm.trans M.unit_center.symm)

theorem scalar_central (a : kˣ) : M.scalar a ∈ Subgroup.center M.Dˣ :=
  M.scalar_range.le ⟨a,rfl⟩

theorem scalar_degree (a : kˣ) : degree M.fields.χ (M.scalar a) = 0 := by
  rw [degree_eq_zero,M.main.kernel]
  exact M.main.scalars (M.unit_center.le (M.scalar_central a))

def twistHom (a : kˣ) : M.Dˣ →* M.Dˣ where
  toFun x := x * (M.scalar a) ^ degree M.fields.χ x
  map_one' := by simp
  map_mul' x y := by
    rw [degree_mul,zpow_add,mul_assoc,mul_assoc,← mul_assoc y,
      Subgroup.mem_center_iff.mp (zpow_mem (M.scalar_central a) _) y,mul_assoc]

theorem twist_degree (a : kˣ) (x : M.Dˣ) :
    degree M.fields.χ (M.twistHom a x) = degree M.fields.χ x := by
  change degree M.fields.χ (x * _) = _
  rw [degree_mul,← map_zpow,M.scalar_degree,add_zero]

theorem twist_comp (a b : kˣ) (x : M.Dˣ) :
    M.twistHom a (M.twistHom b x) = M.twistHom (a*b) x := by
  change M.twistHom b x * (M.scalar a)^degree M.fields.χ (M.twistHom b x) = _
  rw [twist_degree]
  change x * (M.scalar b) ^ degree M.fields.χ x * _ = x * (M.scalar (a*b)) ^ degree M.fields.χ x
  rw [mul_comm a b,map_mul,mul_assoc,
    (show Commute (M.scalar b) (M.scalar a) from Subgroup.mem_center_iff.mp (M.scalar_central a) _).mul_zpow]

theorem twist_identity (x : M.Dˣ) : M.twistHom 1 x = x := by
  change x * (M.scalar 1)^degree M.fields.χ x = _
  rw [map_one,one_zpow,mul_one]

def centralTwist : kˣ →* MulAut M.Dˣ where
  toFun a :=
    { toFun := M.twistHom a
      map_mul' := map_mul (M.twistHom a)
      invFun := M.twistHom a⁻¹
      left_inv := fun x => by rw [twist_comp,inv_mul_cancel,twist_identity]
      right_inv := fun x => by rw [twist_comp,mul_inv_cancel,twist_identity] }
  map_one' := MulEquiv.ext M.twist_identity
  map_mul' a b := MulEquiv.ext fun x => (M.twist_comp a b x).symm

theorem centralTwist_apply (a : kˣ) (x : M.Dˣ) :
    M.centralTwist a x = x * M.scalar a ^ degree M.fields.χ x := rfl

theorem degreeOne (a : kˣ) :
    M.centralTwist a M.fields.minus = M.fields.minus * M.scalar a := by
  rw [centralTwist_apply,M.fields.degree_minus,zpow_one]

theorem centralTwist_injective : Function.Injective M.centralTwist := by
  intro a b he
  have hh := DFunLike.congr_fun he M.fields.minus
  rw [degreeOne,degreeOne] at hh
  exact M.scalar_inj (mul_left_cancel hh)

theorem centralTwist_N (a : kˣ) (x : M.N) : M.centralTwist a x.val = x.val := by
  rw [centralTwist_apply,(degree_eq_zero _).mpr (M.main.kernel.ge x.prop),zpow_zero,mul_one]

abbrev fixedN := (restrictDerived M.Dˣ).ker

theorem fix_iff (g : MulAut M.Dˣ) : g ∈ M.fixedN ↔ ∀ x : M.N, g x.val = x.val := by
  rw [fixedN,MonoidHom.mem_ker]
  exact ⟨fun h x => congrArg Subtype.val (DFunLike.congr_fun h x),
    fun h => MulEquiv.ext (fun x => Subtype.ext (h x))⟩


theorem fixes_difference {g : MulAut M.Dˣ} (hg : g ∈ M.fixedN) (x : M.Dˣ) :
    x⁻¹*g x ∈ Subgroup.center M.Dˣ := by
  rw [← M.centralizer_N]
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  have hc := (M.fix_iff g).mp hg (restrictConj M.N x ⟨y,hy⟩)
  change g (MulAut.conj x y) = MulAut.conj x y at hc
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv,
    show g y = y from (M.fix_iff g).mp hg ⟨y,hy⟩] at hc
  rw [← commutatorElement_eq_one_iff_mul_comm]
  have he : MulAut.conj (x⁻¹*g x) y = y := by
    rw [map_mul,MulAut.mul_apply,show MulAut.conj (g x) y = MulAut.conj x y from hc,
      ← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply]
  rw [commutatorElement_eq_one_iff_mul_comm]
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at he
  exact he.symm

theorem degree_zpow (x : M.Dˣ) (n : ℤ) :
    degree M.fields.χ (x^n) = n * degree M.fields.χ x := by
  rw [degree,map_zpow,toAdd_zpow,smul_eq_mul]; rfl

theorem divide_degree (x : M.Dˣ) :
    x * (M.fields.minus ^ degree M.fields.χ x)⁻¹ ∈ M.N := by
  change _ ∈ M.fields.N
  rw [← M.main.kernel,← degree_eq_zero,degree_mul,degree_inv,M.degree_zpow,
    M.fields.degree_minus,mul_one,add_neg_cancel]

theorem fixed_twist {g : MulAut M.Dˣ} (hg : g ∈ M.fixedN) :
    ∃ a : kˣ, M.centralTwist a = g := by
  obtain ⟨a,ha⟩ := M.scalar_range.ge (M.fixes_difference hg M.fields.minus)
  have he : g M.fields.minus = M.fields.minus*M.scalar a := by rw [ha,mul_inv_cancel_left]
  refine ⟨a,MulEquiv.ext (fun x => ?_)⟩
  let n := degree M.fields.χ x
  have hh : g (x * (M.fields.minus ^ n)⁻¹) = x * (M.fields.minus ^ n)⁻¹ :=
    (M.fix_iff g).mp hg ⟨_,M.divide_degree x⟩
  have hs : Commute M.fields.minus (M.scalar a) :=
    Subgroup.mem_center_iff.mp (M.scalar_central a) _
  rw [map_mul,map_inv,map_zpow,he,hs.mul_zpow,mul_inv_eq_iff_eq_mul,mul_assoc x,
    inv_mul_cancel_left] at hh
  exact hh.symm

theorem twist_range : M.centralTwist.range = M.fixedN := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact (M.fix_iff _).mpr (M.centralTwist_N a)
  exact fun _ => M.fixed_twist

def twistEquiv : kˣ ≃* M.fixedN :=
  (MonoidHom.ofInjective M.centralTwist_injective).trans (MulEquiv.subgroupCongr M.twist_range)

theorem twistEquiv_val (a : kˣ) : (M.twistEquiv a).val = M.centralTwist a := rfl

end Model
end
end FreeCenter
