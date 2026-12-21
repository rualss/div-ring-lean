module

public import FreeCenter.Series.Embedding
public import FreeCenter.Module.Coordinates

/-! Expansion of elements of D in two skew series and the extension
of τ to Q, `aux:series`, `aux:embedding`. Only Q is subjected to τ. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


def reflectQ : T.Q →+* T.Q where
  toFun x := ⟨ad T.sD x, T.Q_ad x.prop⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem reflectQ_val (x) : (T.reflectQ x : T.D) = ad T.sD (x : T.D) := rfl
theorem reflectQ_square (x) : T.reflectQ (T.reflectQ x) * T.cQ = T.cQ*x := by
  apply Subtype.ext
  change ad T.sD (ad T.sD (x : T.D))*T.inE T.c = T.inE T.c * x
  rw [← ad_mul,← pow_two,T.sD_square]
  exact ((ad_eq_iff ..).mp rfl).symm

theorem reflectQ_c : T.reflectQ T.cQ = T.cQ := by
  apply Subtype.ext
  change ad T.sD (T.inE T.c) = _
  rw [ad_eq_iff]
  change (T.sD : T.D)*T.inE T.c = T.inE T.c*T.sD
  rw [← square_D,mul_assoc]

def τQ : T.Q ≃+* T.Q := RingEquiv.ofBijective T.reflectQ ⟨T.reflectQ.injective, by
  intro x
  refine ⟨T.cQ⁻¹ * T.reflectQ x * T.cQ,?_⟩
  rw [map_mul,map_mul,map_inv₀,reflectQ_c,mul_assoc,T.reflectQ_square,inv_mul_cancel_left₀ T.cQ_ne]⟩

theorem τQ_val (x) : (T.τQ x : T.D) = ad T.sD (x : T.D) := rfl
theorem τQ_t : T.τQ T.tQ = T.tQ⁻¹ := Subtype.ext T.ad_s_t
theorem τQ_base (x) : T.τQ (T.baseQ x) = T.baseQ (T.τ x) := Subtype.ext (T.ad_s x)

/-- Coordinates are left coefficients in the basis 1,s. -/
def coordinates : T.Q × T.Q ≃+ T.D :=
  AddEquiv.ofBijective (Quadratic.make T.Q.subtype T.sD) (Quadratic.bijective T.D_decomposition)

theorem coordinates_apply (p q : T.Q) :
    T.coordinates (p,q) = (p : T.D) + (q : T.D)*T.sD := rfl

theorem coordinates_mul (a b d e) :
    T.coordinates (a,b) * T.coordinates (d,e) =
      T.coordinates (a*d+b*T.τQ e*T.cQ,a*e+b*T.τQ d) :=
  Quadratic.make_mul (f := T.Q.subtype) (τ := T.τQ) (c := T.cQ)
    T.square_D (fun _ => (ad_eq_iff ..).mp rfl) _ _ _ _

theorem coordinates_single (x : T.Q) : T.coordinates (x,0) = (x : T.D) := by
  simp [coordinates_apply]

theorem coordinates_s (a b : T.Q) :
    (T.sD : T.D) * T.coordinates (a,b) = T.coordinates (T.τQ b*T.cQ,T.τQ a) := by
  rw [← show T.coordinates (0,1) = (T.sD : T.D) from by simp [coordinates_apply],
    T.coordinates_mul]
  simp

/-- Pair of series in line 1038. -/
def expansion : T.D →+ T.Series × T.Series :=
  ((Series.embed T).toAddMonoidHom.prodMap (Series.embed T).toAddMonoidHom).comp
    T.coordinates.symm.toAddMonoidHom

theorem expansion_apply (x y : T.Q) :
    T.expansion (T.coordinates (x,y)) = (Series.embed T x, Series.embed T y) :=
  congrArg (fun p : T.Q × T.Q => (Series.embed T p.1,Series.embed T p.2))
    (T.coordinates.symm_apply_apply _)

theorem expansion_injective : Function.Injective T.expansion := by
  intro a b he
  obtain ⟨⟨x,y⟩,rfl⟩ := T.coordinates.surjective a
  obtain ⟨⟨d,e⟩,rfl⟩ := T.coordinates.surjective b
  rw [expansion_apply,expansion_apply,Prod.mk.injEq] at he
  rw [(Series.embed T).injective he.1,(Series.embed T).injective he.2]

theorem expansion_base (a) : T.expansion (T.inE a) = (Series.constant T a,0) := by
  have he := T.expansion_apply (T.baseQ a) 0
  rw [Series.embed_base,map_zero,coordinates_single] at he
  exact he

theorem expansion_left (a : T.E) (x : T.D) :
    T.expansion (T.inE a * x) =
      (Series.constant T a * (T.expansion x).1,Series.constant T a * (T.expansion x).2) := by
  obtain ⟨⟨b,c⟩,rfl⟩ := T.coordinates.surjective x
  rw [show T.inE a = T.coordinates (T.baseQ a,0) from (T.coordinates_single (T.baseQ a)).symm,
    coordinates_mul,expansion_apply,expansion_apply]
  simp only [zero_mul,add_zero,map_mul,Series.embed_base]

theorem expansion_right (x : T.D) (a : T.E) :
    T.expansion (x*T.inE a) = ((T.expansion x).1 * Series.constant T a,
      (T.expansion x).2 * Series.constant T (T.τ a)) := by
  obtain ⟨⟨b,c⟩,rfl⟩ := T.coordinates.surjective x
  rw [show T.inE a = T.coordinates (T.baseQ a,0) from (T.coordinates_single (T.baseQ a)).symm,
    coordinates_mul,expansion_apply,expansion_apply,τQ_base]
  simp only [map_zero,mul_zero,zero_mul,zero_add,add_zero,map_mul,Series.embed_base]

end Twins
end
end FreeCenter
