module

public import FreeCenter.Series.Complete

/-! The inclusion Q → E((t;σ)) on the prescribed coefficients
and all Laurent monomials, `aux:series`, `aux:embedding`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


namespace Series


attribute [local instance] Twins.shiftAction

def powers : Multiplicative ℤ →* T.Series where
  toFun g := single T g.toAdd 1
  map_one' := map_one (constant T)
  map_mul' g h := by rw [toAdd_mul,single_mul,map_one,one_mul]

def t := (powers T).toHomUnits (Multiplicative.ofAdd 1)

theorem power (n : ℤ) : (t T : T.Series)^n = single T n 1 := by
  change (powers T (Multiplicative.ofAdd 1))^n = _
  rw [← map_zpow]
  exact congrArg (powers T) (show (Multiplicative.ofAdd 1 : Multiplicative ℤ)^n =
    Multiplicative.ofAdd n by
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow]
      exact (smul_eq_mul n (1 : ℤ)).trans (mul_one _))

theorem twist (g : Multiplicative ℤ) (x : T.E) :
    constant T (g • x) = ad ((powers T).toHomUnits g) (constant T x) := by
  symm
  rw [ad_eq_iff]
  change single T g.toAdd 1 * single T 0 x = single T 0 ((T.σ ^ g.toAdd) x) * single T g.toAdd 1
  rw [single_mul,single_mul,add_zero,zero_add,map_one,one_mul,mul_one]

theorem independent : IndependentUnits (constant T) (powers T).toHomUnits := by
  classical
  intro s a he g hg
  have hh (l) : constant T (a l) * ((powers T).toHomUnits l : T.Series) =
      single T l.toAdd (a l) := by
    change single T 0 (a l) * single T l.toAdd 1 = _
    rw [single_mul,map_one,mul_one,zero_add]
  have h := congrArg (entry T g.toAdd) he
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem g hg] at h
  · rw [hh] at h
    change coeff T _ g.toAdd = 0 at h
    rwa [coeff_single,ite_eq_left rfl] at h
  · intro l _ hl
    rw [hh]
    exact (coeff_single ..).trans (ite_eq_right (fun h => hl.symm (Multiplicative.toAdd.injective h)))

def polynomial : T.Laurent →+* T.Series :=
  SkewGroup.substitute (constant T) (powers T).toHomUnits (twist T)

theorem polynomial_injective : Function.Injective (polynomial T) :=
  SkewGroup.substitute_injective _ _ (twist T) (independent T)

theorem polynomial_single (n : ℤ) (x : T.E) :
    polynomial T (SkewMonoidAlgebra.single (Multiplicative.ofAdd n) x) = single T n x := by
  rw [polynomial,SkewGroup.substitute_single]
  change single T 0 x * single T n 1 = _
  rw [single_mul,map_one,mul_one,zero_add]

theorem q_exists : ∃ f : T.Q →+* T.Series,
    ∀ x : T.Laurent, f ⟨T.poly x,T.poly_mem x⟩ = polynomial T x := by
  obtain ⟨j,hj,hf⟩ := T.Q_fractions
  let _ := SkewGroup.oreSet (G := Multiplicative ℤ) (A := T.E)
  obtain ⟨f,he,_⟩ := Ore.extend hf (polynomial T) (polynomial_injective T)
  exact ⟨f,fun x => (congrArg f (show (⟨T.poly x,T.poly_mem x⟩ : T.Q) = j x
    from Subtype.ext (DFunLike.congr_fun hj.symm x))).trans (DFunLike.congr_fun he x)⟩

def embed := (q_exists T).choose

theorem embed_poly (x : T.Laurent) :
    embed T ⟨T.poly x,T.poly_mem x⟩ = polynomial T x := (q_exists T).choose_spec x

end Series

def baseQ : T.E →+* T.Q := T.inE.toRingHom.codRestrict _ T.coeff_mem
def tQ : T.Q := ⟨T.tD,T.t_mem⟩
def cQ : T.Q := T.baseQ T.c

theorem tQ_ne : T.tQ ≠ 0 := fun h => T.tD.ne_zero (congrArg Subtype.val h)
theorem cQ_ne : T.cQ ≠ 0 := (map_ne_zero_iff T.baseQ T.baseQ.injective).mpr T.c.ne_zero

namespace Series

attribute [local instance] Twins.shiftAction

theorem embed_single (n : ℤ) (x : T.E) :
    embed T (T.baseQ x * T.tQ ^ n) = single T n x := by
  rw [← polynomial_single,← embed_poly]
  apply congrArg
  apply Subtype.ext
  change T.Q.subtype (_ * _) = T.poly _
  rw [map_mul,map_zpow₀,T.poly_single]
  rfl

theorem embed_base (x) : embed T (T.baseQ x) = constant T x := by
  have h := embed_single T 0 x
  rw [zpow_zero,mul_one] at h
  exact h

theorem embed_t : embed T T.tQ = t T := by
  have h := embed_single T 1 1
  rw [map_one,one_mul,zpow_one] at h
  exact h

end Series
end Twins
end
end FreeCenter
