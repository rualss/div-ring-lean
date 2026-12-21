module

public import FreeCenter.Fields.Ring

/-! Division and fractions for the concrete ring of §5.
Covers `prop:division` and the degree calculation in `prop:module`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


/-- D as the fraction division ring of R. -/
def D := (model T.f.toRingHom T.g.toRingHom).D

instance : DivisionRing T.D := (model T.f.toRingHom T.g.toRingHom).ring
instance : Algebra k T.D := Amalgam.algebra T.f.toRingHom T.g.toRingHom k
  (fun a => ⟨algebraMap k T.E a, T.f.commutes a, T.g.commutes a⟩)

def ofR : T.R →+* T.D := (model T.f.toRingHom T.g.toRingHom).of

theorem full : FullFraction T.ofR := Amalgam.full T.f.toRingHom T.g.toRingHom
theorem fractions : LeftFractions T.ofR := T.alt.fractions T.full
theorem right_fractions (x : T.D) : ∃ a b, a ≠ 0 ∧ x*T.ofR a = T.ofR b :=
  T.alt.right_fractions T.fractions x

def inA : T.A →ₐ[k] T.D where
  toRingHom := T.ofR.comp T.i₀
  commutes' _ := rfl
def inB : T.B →ₐ[k] T.D where
  toRingHom := T.ofR.comp T.i₁
  commutes' a := by
    change T.ofR (T.i₁ (algebraMap k T.B a)) = T.ofR (T.i₀ (algebraMap k T.A a))
    rw [← T.g.commutes,← T.f.commutes,T.agree]
def inE := T.inA.comp T.f

def inR : T.Rˣ →* T.Dˣ := Units.map T.ofR.toMonoidHom
def inU := umap T.inE
def sD := T.inR T.s
def tD := T.inR T.t
def cD := T.inU T.c

theorem inA_base (x) : T.inA (T.f x) = T.inE x := rfl
theorem inB_base (x) : T.inB (T.g x) = T.inE x := congrArg T.ofR (T.i_right x)
theorem inR_val (x) : (T.inR x : T.D) = T.ofR x := rfl

theorem ad_t (x) : ad T.tD (T.inE x) = T.inE (T.σ x) :=
  (ad_eq_iff ..).mpr (by
    change T.ofR _ * T.ofR (T.i x) = T.ofR (T.i (T.σ x)) * T.ofR _
    rw [← map_mul,← map_mul,T.exchange_t])

theorem ad_s (x) : ad T.sD (T.inE x) = T.inE (T.τ x) :=
  (ad_eq_iff ..).mpr (by
    change T.ofR _ * T.ofR (T.i x) = T.ofR (T.i (T.τ x)) * T.ofR _
    rw [← map_mul,← map_mul,T.exchange_s])

theorem sD_square : T.sD ^ 2 = T.cD := by
  rw [sD,← map_pow,T.square_s]; rfl

theorem sD_reflect : MulAut.conj T.sD T.tD = T.tD⁻¹ := by
  have he := congrArg T.inR T.reflect_t
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv,map_inv] at he
  exact he

theorem s₁_eq : umap T.inB T.s₁ = T.tD*T.sD :=
  (congrArg T.inR T.ts).symm.trans (map_mul ..)

theorem s₁_square : (T.tD*T.sD)^2 = T.cD := by
  rw [← T.s₁_eq]
  exact ((map_pow T.inR T.s' 2).symm.trans (congrArg T.inR T.square_s'))

/-- Both sides of the Euclidean algorithm use the same integer. -/
theorem euclidean {x : T.R} (hx : x ≠ 0) (y : T.R) :
    (∃ q, y - x*q = 0 ∨ T.alt.degree (y - x*q) < T.alt.degree x) ∧
    (∃ q, y - q*x = 0 ∨ T.alt.degree (y - q*x) < T.alt.degree x) :=
  ⟨T.alt.euclidean hx _,T.alt.left_euclidean hx _⟩

theorem codims {x : T.R} (hx : x ≠ 0) :
    T.alt.FiniteCodim x ∧ T.alt.dual.FiniteCodim (MulOpposite.op x) ∧
    T.alt.codim x = 2*T.alt.degree x ∧ T.alt.dual.codim (MulOpposite.op x) = 2*T.alt.degree x :=
  T.alt.codim_both hx

def χ : T.Dˣ →* Multiplicative ℤ := T.alt.character T.fractions

theorem degree_R {x : T.R} {d : T.Dˣ} (hd : (d : T.D) = T.ofR x) :
    degree T.χ d = T.alt.degree x := T.alt.character_apply T.fractions hd

theorem degree_quotient {x y : T.R} {d : T.Dˣ} (hy : y ≠ 0) (he : (d : T.D) * T.ofR y = T.ofR x) :
    degree T.χ d = (T.alt.degree x : ℤ) - T.alt.degree y :=
  T.alt.character_right T.fractions hy he

theorem degree_unit (u : T.Rˣ) : degree T.χ (T.inR u) = 0 := by
  rw [T.degree_R (T.inR_val u), (T.alt.unit_iff u.ne_zero).mp u.isUnit, Nat.cast_zero]

/-- The two top words in (t−1)s are s₁ and s₀, with coefficients
1 and −1, also in characteristic two. -/
theorem regular_difference : T.alt.Regular ((T.s' : T.R) - T.s) 1 := by
  let a := T.alt
  have hp (j) : a.s j ∈ a.ending 1 j := by
    simpa only [Alternating.word,one_mul] using a.word_end 0 j
  have hn (j) : a.s j ∉ a.ending 1 (!j) := by
    simpa only [Alternating.word,one_mul] using (a.word_height 1 j).2
  change a.Regular (a.s true - a.s false) 1
  refine ⟨sub_mem (a.le_layer _ _ (hp _)) (a.le_layer _ _ (hp _)),?_⟩
  rintro (_ | _) h
  · exact hn true (by simpa using add_mem h (hp false))
  · exact hn false (by simpa using sub_mem (hp true) h)

theorem degree_t_sub_one : T.alt.degree ((T.t : T.R) - 1) = 1 := by
  rw [← T.alt.degree_unit _ T.s,sub_mul,one_mul,← Units.val_mul,T.ts]
  exact T.alt.regular_degree T.regular_difference

theorem t_ne_one : (T.t : T.R) ≠ 1 := by
  intro he
  have h := T.regular_difference.ne
  apply h
  rw [← T.ts,Units.val_mul,he,one_mul,sub_self]

def minus : T.Dˣ := Units.mk0 _ ((map_ne_zero_iff T.ofR T.full.injective).mpr
  (sub_ne_zero.mpr T.t_ne_one))

theorem minus_val : (T.minus : T.D) = (T.tD : T.D) - 1 := by
  change T.ofR (_ - 1) = _
  rw [map_sub,map_one]; rfl

theorem degree_minus : degree T.χ T.minus = 1 := by
  rw [T.degree_R (x := (T.t : T.R) - 1) (d := T.minus) rfl, T.degree_t_sub_one,Nat.cast_one]

theorem surjective : Function.Surjective T.χ := by
  intro m
  refine ⟨T.minus ^ m.toAdd,?_⟩
  rw [map_zpow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow,show (T.χ T.minus).toAdd = 1 from T.degree_minus,smul_eq_mul,mul_one]

end Twins
end
end FreeCenter
