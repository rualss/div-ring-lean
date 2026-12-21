module

public import FreeCenter.Fields.Components

/-! Quadratic coordinates and the action of t in `aux:module`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Quadratic

variable {E A W : Type*} [DivisionRing E] [Ring A] [Ring W]

def make (f : E →+* A) (s : A) : E × E →+ A :=
  AddMonoidHom.mk' (fun p => f p.1 + f p.2*s)
    (fun p q => by rw [Prod.fst_add,Prod.snd_add,map_add,map_add,add_mul,add_add_add_comm])

theorem make_apply (f : E →+* A) (s : A) (a b) :
    make f s (a,b) = f a + f b * s := rfl

theorem make_mul {f : E →+* A} {s : A} {τ : E → E} {c : E}
    (hs : s*s = f c) (he : ∀ a, s*f a = f (τ a)*s) (a b d e) :
    make f s (a,b) * make f s (d,e) =
      make f s (a*d+b*τ e*c,a*e+b*τ d) := by
  simp only [make_apply,map_add,map_mul,add_mul,mul_add,mul_assoc]
  rw [← mul_assoc s (f e),he,he,mul_assoc _ s s,hs]
  abel

theorem bijective {f : E →+* A} {s : A}
    (h : ∀ x : A, ∃! p : E × E, f p.1 + f p.2*s = x) : Function.Bijective (make f s) :=
  ⟨fun _ _ he => (h _).unique he rfl,fun x => (h x).exists⟩

/-- A relation-preserving assignment of the coefficient field and
the extra letter defines a homomorphism on the entire factor. -/
theorem lift {f : E →+* A} {s : A} {τ : E → E} {c : E}
    (hs : s*s = f c) (he : ∀ a, s*f a = f (τ a)*s)
    (h : ∀ x : A, ∃! p : E × E, f p.1 + f p.2*s = x)
    (g : E →+* W) (u : W) (hu : u*u = g c) (hg : ∀ a, u*g a = g (τ a)*u) :
    ∃ l : A →+* W, (∀ a, l (f a) = g a) ∧ l s = u := by
  let e := AddEquiv.ofBijective (make f s) (bijective h)
  let m := (make g u).comp e.symm.toAddMonoidHom
  have hm (p) : m (make f s p) = make g u p := congrArg (make g u) (e.symm_apply_apply _)
  have hc (a) : m (f a) = g a := by
    simpa [make_apply] using hm (a,0)
  have ht : m s = u := by simpa [make_apply] using hm (0,1)
  have hp (x y) : m (x*y) = m x*m y := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (bijective h).surjective x
    obtain ⟨⟨d,r⟩,rfl⟩ := (bijective h).surjective y
    rw [make_mul hs he,hm,hm,hm,make_mul hu hg]
  exact ⟨{ m with map_one' := by simpa using hc 1, map_mul' := hp },hc,ht⟩

def regular (A : Type*) [Ring A] : A →+* AddMonoid.End A where
  toFun := AddMonoid.End.mulLeft
  map_zero' := map_zero _
  map_one' := AddMonoidHom.ext (fun x => one_mul x)
  map_add' := map_add _
  map_mul' a b := AddMonoidHom.ext (fun x => mul_assoc a b x)

end Quadratic

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)

open Quadratic

theorem sq₀ : (T.s₀ : T.A)*T.s₀ = T.f T.c := by
  rw [← Units.val_mul,← pow_two,← T.square₀,umap_val]
theorem sq₁ : (T.s₁ : T.B)*T.s₁ = T.g T.c := by
  rw [← Units.val_mul,← pow_two,← T.square₁,umap_val]

theorem mul_s₀ (a) : (T.s₀ : T.A)*T.f a = T.f (T.τ a)*T.s₀ :=
  (ad_eq_iff ..).mp (T.conj₀ _)
theorem mul_s₁ (a) : (T.s₁ : T.B)*T.g a = T.g (T.σ (T.τ a))*T.s₁ :=
  (ad_eq_iff ..).mp (T.conj₁ _)

/-- The additive coordinate isomorphism E² ≃ V. -/
def coords : T.E × T.E ≃+ T.A :=
  AddEquiv.ofBijective (make T.f.toRingHom T.s₀) (bijective T.repr₀)

theorem coords_apply (a b) : T.coords (a,b) = T.f a + T.f b * T.s₀ := rfl

theorem coords_mul (a b d e) :
    T.coords (a,b)*T.coords (d,e) = T.coords (a*d+b*T.τ e*T.c,a*e+b*T.τ d) :=
  make_mul (f := T.f.toRingHom) (τ := T.τ) T.sq₀ T.mul_s₀ _ _ _ _

theorem scalar_coords (x a b) : T.f x * T.coords (a,b) = T.coords (x*a,x*b) := by
  rw [coords_apply,coords_apply,map_mul,map_mul,mul_add,mul_assoc]

theorem letter_coords (a b) : (T.s₀ : T.A) * T.coords (a,b) = T.coords (T.τ b * T.c,T.τ a) := by
  rw [coords_apply,coords_apply,map_mul,mul_add,← mul_assoc,T.mul_s₀,T.mul_s₀,
    mul_assoc _ (T.s₀ : T.A),T.sq₀,add_comm]

def shift : AddMonoid.End T.A :=
  T.coords.toAddMonoidHom.comp
    (((T.σ.toAddEquiv.prodCongr T.σ.toAddEquiv).toAddMonoidHom).comp T.coords.symm.toAddMonoidHom)

theorem shift_apply (a b) : T.shift (T.coords (a,b)) = T.coords (T.σ a,T.σ b) :=
  congrArg (fun p : T.E × T.E => T.coords (T.σ p.1,T.σ p.2)) (T.coords.symm_apply_apply (a,b))

theorem shift_scalar (x : T.E) : T.shift (T.f x) = T.f (T.σ x) := by
  simpa only [coords_apply,map_zero,zero_mul,add_zero] using T.shift_apply x 0

theorem shift_one : T.shift 1 = 1 := by simpa using T.shift_scalar 1

theorem shift_mul (a : T.E) (x : T.A) : T.shift (T.f a*x) = T.f (T.σ a)*T.shift x := by
  obtain ⟨⟨b,c⟩,rfl⟩ := T.coords.surjective x
  rw [scalar_coords,shift_apply,map_mul,map_mul,shift_apply,scalar_coords]

def secondOp : AddMonoid.End T.A := T.shift * regular T.A T.s₀

theorem second_apply (x) : T.secondOp x = T.shift (T.s₀*x) := rfl

theorem second_square : T.secondOp * T.secondOp = regular T.A (T.f T.c) := by
  apply AddMonoidHom.ext
  intro x
  change T.shift (T.s₀ * T.shift (T.s₀*x)) = T.f T.c*x
  obtain ⟨⟨a,b⟩,rfl⟩ := T.coords.surjective x
  rw [letter_coords,shift_apply,letter_coords,shift_apply,scalar_coords,T.flip,map_mul,
    T.flip,map_mul,map_mul,T.fixed,map_mul]
  simp only [AlgEquiv.apply_symm_apply]
  have h (x) : T.τ (T.τ x) * T.c = T.c * x := by
    apply T.f.toRingHom.injective
    change T.f _ = T.f _
    rw [map_mul,map_mul,← T.sq₀,← mul_assoc,← T.mul_s₀,mul_assoc,← T.mul_s₀,mul_assoc]
  have ht : T.τ T.c = T.c := T.f.toRingHom.injective (by
    change T.f _ = T.f _
    rw [← T.conj₀,← T.sq₀,ad_eq_iff,mul_assoc])
  simp only [ht,h]

end Twins
end
end FreeCenter
