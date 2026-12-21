module

public import FreeCenter.Recovery.Generic

/-! The quotient of two canonical lifts gives the unique section
on all units, `lem:uce`, lines 1547–1556. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


variable {A : Type w} [Group A] {π : A →* Vˣ}

theorem EC.common_right (h : EC k V) {t : Vˣ} (ht : TransUnit k t) (a b : Vˣ) :
    ∃ w, TransUnit k w ∧ TransUnit k (b*w) ∧ TransUnit k (a*(b*w)) := by
  obtain ⟨w,hw⟩ := h.generic_units ht ![1,b,a*b]
  refine ⟨w,?_,hw 1,?_⟩
  · simpa using hw 0
  rw [← mul_assoc]
  exact hw 2

namespace SigmaLift

variable (s : SigmaLift k π)

theorem independent (h : EC k V) (hp : CentralExtension π)
    {a w v : Vˣ} (hw : TransUnit k w) (haw : TransUnit k (a*w))
    (hv : TransUnit k v) (hav : TransUnit k (a*v)) :
    s.val (a*w) * (s.val w)⁻¹ = s.val (a*v) * (s.val v)⁻¹ := by
  let t (i : Bool) := if i then v else w
  let x (p : Bool × Bool) := if p.2 then a*t p.1 else t p.1
  let b (p : Bool × Bool) := (t p.1)⁻¹
  have hx : ∀ p, TransUnit k (x p) := by
    rintro ⟨i,j⟩
    cases i <;> cases j
    · exact hw
    · exact haw
    · exact hv
    · exact hav
  obtain ⟨z,hz⟩ := h.auxiliary_pairs x b hx
  have he (p) : s.val (x p * (b p*z)) = s.val (x p) * s.val (b p*z) := by
    obtain ⟨hy,g,hg,he⟩ := hz p
    exact s.multiplicative h hp (hx p) hy hg he
  have hu (i : Bool) : s.val (a*z)*(s.val z)⁻¹ = s.val (a*t i)*(s.val (t i))⁻¹ := by
    have h₀ : s.val (t i*((t i)⁻¹*z)) = s.val (t i)*s.val ((t i)⁻¹*z) := he (i,false)
    have h₁ : s.val (a*t i*((t i)⁻¹*z)) = s.val (a*t i)*s.val ((t i)⁻¹*z) := he (i,true)
    rw [mul_inv_cancel_left] at h₀
    rw [mul_assoc,mul_inv_cancel_left] at h₁
    rw [h₀,h₁,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact (hu false).symm.trans (hu true)

include s in
theorem section_exists (h : EC k V) (hp : CentralExtension π)
    {t : Vˣ} (ht : TransUnit k t) :
    ∃ f : Vˣ →* A, π.comp f = MonoidHom.id Vˣ := by
  have hex (a : Vˣ) : ∃ v, TransUnit k v ∧ TransUnit k (a*v) := by
    obtain ⟨v,hv,ha,_⟩ := h.common_right ht 1 a
    exact ⟨v,hv,ha⟩
  choose v hv ha using hex
  let f (a : Vˣ) := s.val (a*v a)*(s.val (v a))⁻¹
  have hf (a w) (h₁ : TransUnit k w) (h₂ : TransUnit k (a*w)) :
      f a = s.val (a*w)*(s.val w)⁻¹ := s.independent h hp (hv a) (ha a) h₁ h₂
  have ho : f 1 = 1 := by simp [f]
  have hm (a b) : f (a*b) = f a * f b := by
    obtain ⟨w,h₀,h₁,h₂⟩ := h.common_right ht a b
    rw [hf _ _ h₁ h₂,hf b w h₀ h₁,hf (a*b) w h₀ (by rwa [mul_assoc]),mul_assoc,
      mul_assoc,inv_mul_cancel_left]
  refine ⟨⟨⟨f,ho⟩,hm⟩,MonoidHom.ext (fun a => ?_)⟩
  change π (s.val (a*v a)*(s.val (v a))⁻¹) = a
  rw [map_mul,map_inv,s.lift (ha a),s.lift (hv a),mul_inv_cancel_right]

end SigmaLift

theorem EC.unique_section (h : EC k V) {t : Vˣ} (ht : TransUnit k t)
    (hp : CentralExtension π) : ∃! f : Vˣ →* A, π.comp f = MonoidHom.id Vˣ := by
  obtain ⟨s⟩ := h.sigma_exists hp
  obtain ⟨f,hf⟩ := s.section_exists h hp ht
  have := h.perfect
  exact ⟨f,hf,fun g hg => CentralKernel.lift_unique hp.central
    (fun x => DFunLike.congr_fun (hg.trans hf.symm) x)⟩

end
end FreeCenter
