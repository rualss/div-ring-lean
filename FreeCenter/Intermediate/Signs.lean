module

public import FreeCenter.Intermediate.Classification
public import Mathlib.Algebra.Ring.Aut

/-! Independent sign changes for `thm:fields`(c). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section


def Signs (k : Type*) [Field k] : Subgroup kˣ where
  carrier := {a | (a : k)^2 = 1}
  one_mem' := by change (↑(1 : kˣ) : k)^2 = 1; simp
  mul_mem' := fun {a b} ha hb => by
    change (↑(a*b) : k)^2 = 1
    rw [Units.val_mul,mul_pow,show (a : k)^2 = 1 from ha,show (b : k)^2 = 1 from hb,one_mul]
  inv_mem' := fun {a} ha => by
    change (↑a⁻¹ : k)^2 = 1
    rw [Units.val_inv_eq_inv_val,inv_pow,show (a : k)^2 = 1 from ha,inv_one]

variable {k : Type v} [Field k]

def signVal (s : Signs k) : k := s.val

theorem signVal_cases (s : Signs k) : signVal s = 1 ∨ signVal s = -1 := sq_eq_one_iff.mp s.prop
theorem signVal_mul (s t : Signs k) : signVal (s*t) = signVal s * signVal t := rfl
theorem signVal_sq (s : Signs k) : signVal s * signVal s = 1 :=
  (pow_two _).symm.trans s.prop
theorem signVal_injective : Function.Injective (signVal (k := k)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

instance sign_char_two [CharP k 2] : Subsingleton (Signs k) := by
  have he (a : Signs k) : signVal a = 1 := (signVal_cases a).elim id (fun e => e.trans (CharTwo.neg_eq _))
  exact ⟨fun a b => signVal_injective ((he a).trans (he b).symm)⟩

theorem change_sign {A D : Type*} [DivisionRing A] [DivisionRing D] [Algebra k D]
    (G : Grading A) (i : A →+* D) (s : Signs k) :
    ∃ f : A →+* D, (∀ a, G.Even a → f a = i a) ∧
      ∀ a, G.Odd a → f a = algebraMap k D (signVal s) * i a := by
  rcases signVal_cases s with h | h
  · exact ⟨i,fun _ _ => rfl,fun _ _ => by rw [h,map_one,one_mul]⟩
  refine ⟨i.comp G.sign.toRingHom,fun a ha => ?_,fun a ha => ?_⟩
  · change i (G.sign a) = _
    rw [G.sign_apply,ha,sub_zero,sub_zero]
  · change i (G.sign a) = _
    rw [G.sign_apply,ha,sub_self,zero_sub,map_neg,h,map_neg,map_one,neg_one_mul]

namespace Twins

variable (T : Twins.{u} k)

def fixing : Subgroup (RingAut T.D) where
  carrier := {f | ∀ a, f (T.inE a) = T.inE a}
  one_mem' _ := rfl
  mul_mem' := fun {f _} hf hg a => (congrArg f (hg a)).trans (hf a)
  inv_mem' := fun {f} hf a => f.symm_apply_eq.mpr (hf a).symm

theorem ext_D {W : Type*} [Ring W] {f g : T.D →+* W}
    (h : ∀ a, f (T.inE a) = g (T.inE a)) (hs : f T.sD = g T.sD)
    (ht : f (↑(T.tD*T.sD) : T.D) = g (↑(T.tD*T.sD) : T.D)) : f = g := by
  apply T.fractions.hom_ext
  suffices hh : f.comp T.ofR = g.comp T.ofR from fun _ => DFunLike.congr_fun hh _
  apply Amalgam.hom_ext (f := T.f.toRingHom) (g := T.g.toRingHom)
  · intro a
    change f (T.inA a) = g (T.inA a)
    obtain ⟨⟨x,y⟩,rfl,_⟩ := T.repr₀ a
    change f (T.inA (T.f x + T.f y*T.s₀)) = _
    have hs' : f (T.inA T.s₀) = g (T.inA T.s₀) := hs
    simp only [map_add,map_mul,inA_base,h,hs']
  · intro b
    change f (T.inB b) = g (T.inB b)
    obtain ⟨⟨x,y⟩,rfl,_⟩ := T.repr₁ b
    change f (T.inB (T.g x + T.g y*T.s₁)) = _
    have ht' : f (T.inB T.s₁) = g (T.inB T.s₁) := by rw [T.s₁_val]; exact ht
    simp only [map_add,map_mul,inB_base,h,ht']

theorem signed_map (h : DifferenceClosed T.σ) (a b : Signs k) :
    ∃ f : T.D →+* T.D, (∀ x, f (T.inE x) = T.inE x) ∧
      f T.sD = algebraMap k T.D (signVal a) * T.sD ∧
      f (↑(T.tD*T.sD) : T.D) = algebraMap k T.D (signVal b) * (↑(T.tD*T.sD) : T.D) := by
  obtain ⟨p,hp,hp'⟩ := change_sign T.GA T.inA.toRingHom a
  obtain ⟨q,hq,hq'⟩ := change_sign T.GB T.inB.toRingHom b
  have hi (x) : p (T.f x) = T.inE x :=
    hp _ (T.GA.mem_even.mp (T.even₀ ▸ range_self _ _))
  have hj (x) : q (T.g x) = T.inE x :=
    (hq _ (T.GB.mem_even.mp (T.even₁ ▸ range_self _ _))).trans (T.inB_base _)
  obtain ⟨r,⟨hr,hs⟩,_⟩ := T.coproduct p q (RingHom.ext fun x => (hi x).trans (hj x).symm)
  have := T.simple_ring h
  obtain ⟨f,hf,_⟩ := Ore.extend T.fractions r r.injective
  have hf₀ (x) : f (T.inA x) = p x := DFunLike.congr_fun
    (show (f.comp T.ofR).comp T.i₀ = p from by rw [hf,hr]) x
  have hf₁ (x) : f (T.inB x) = q x := DFunLike.congr_fun
    (show (f.comp T.ofR).comp T.i₁ = q from by rw [hf,hs]) x
  refine ⟨f,fun x => (hf₀ _).trans (hi x),(hf₀ _).trans (hp' _ T.odd₀),?_⟩
  rw [← T.s₁_val]
  exact (hf₁ _).trans (hq' _ T.odd₁)

theorem signed_aut (h : DifferenceClosed T.σ) (a b : Signs k) :
    ∃ f : T.fixing, f.val T.sD = algebraMap k T.D (signVal a) * T.sD ∧
      f.val (↑(T.tD*T.sD) : T.D) = algebraMap k T.D (signVal b) * (↑(T.tD*T.sD) : T.D) := by
  obtain ⟨f,hf,hs,ht⟩ := T.signed_map h a b
  have hc (c : k) : f (algebraMap k T.D c) = algebraMap k T.D c := by rw [← T.inE.commutes,hf]
  have hi : f.comp f = RingHom.id _ := by
    apply T.ext_D
    · intro x; rw [RingHom.comp_apply,hf,hf]; rfl
    · rw [RingHom.comp_apply,hs,map_mul,hc,hs,← mul_assoc,← map_mul,signVal_sq,map_one,one_mul]
      rfl
    · rw [RingHom.comp_apply,ht,map_mul,hc,ht,← mul_assoc,← map_mul,signVal_sq,map_one,one_mul]
      rfl
  have he : Function.Involutive f := fun x => DFunLike.congr_fun hi x
  exact ⟨⟨RingEquiv.ofBijective f he.bijective,hf⟩,hs,ht⟩

end Twins
end
end FreeCenter
