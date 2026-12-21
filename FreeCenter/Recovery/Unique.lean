module

public import FreeCenter.Recovery.Surjectivity

/-! Uniqueness including orientation in `thm:A`, `thm:C`.
One pair x, 1+x with x³ ≠ 1 suffices to exclude a simultaneous
direct and reverse description. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open MulOpposite

variable {D L : Type*} [DivisionRing D] [DivisionRing L]


theorem TransUnit.cube {k : Type*} [Field k] [Algebra k D] {x : Dˣ} (hx : TransUnit k x) :
    x^3 ≠ 1 := by
  intro he
  have hn := hx.pow (n := 3) (by decide)
  rw [he,TransUnit,Units.val_one] at hn
  exact transcendental_not_scalar hn (one_mem _)

namespace Orientation

theorem impossible_inverse {a b : Lˣ} (ha : a^3 ≠ 1) (hb : (b : L) = 1+a)
    (he : (↑b⁻¹ : L) = 1 + (↑a⁻¹ : L)) : False := by
  have hh := Units.mul_inv b
  rw [he,hb,add_mul,one_mul,mul_add,mul_one,Units.mul_inv,add_assoc,
    add_eq_left] at hh
  have he' : (↑a⁻¹ : L) + ((a : L)+1) = 0 := hh
  have hn := congrArg (fun z : L => z * a) he'
  rw [add_mul,Units.inv_mul,add_mul,one_mul,zero_mul,add_eq_zero_iff_neg_eq] at hn
  have hm := congrArg (fun z : L => z * a) hn
  rw [neg_mul,one_mul,add_mul] at hm
  apply ha
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_one,pow_succ,sq]
  apply add_right_cancel (b := (a : L)*(a : L))
  rw [← hm,neg_eq_iff_add_eq_zero,add_comm (a : L),add_assoc,← hn,add_neg_cancel]

theorem incompatible (f : D ≃+* L) (g : D ≃+* Lᵐᵒᵖ) {x y : Dˣ}
    (hx : x^3 ≠ 1) (hy : (y : D) = 1 + x)
    (he : theta (.inl f) x = theta (.inr g) x) (he' : theta (.inl f) y = theta (.inr g) y) :
    False := by
  let e := theta (.inl f : Orientation D L)
  have hc : e x ^ 3 ≠ 1 := fun h => hx (e.injective ((map_pow e x 3).trans
    (h.trans (map_one e).symm)))
  have hh : (e y : L) = 1 + e x := by rw [direct,hy,map_add,map_one,direct]
  have hi {z : Dˣ} (h : e z = theta (.inr g) z) :
      (↑(e z)⁻¹ : L) = unop (g z) := by
    rw [Units.val_inv_eq_inv_val,h,reverse,inv_inv]
  exact impossible_inverse hc hh (by rw [hi he',hi he,hy,map_add,map_one,unop_add,unop_one])

variable {G : Type*} [Group G] (i : G →* Dˣ)

def RingGenerating := NonUnitalSubring.closure (Set.range fun x => (i x : D)) = ⊤

def Witness := ∃ x y, (i x)^3 ≠ 1 ∧ (i y : D) = 1 + i x

theorem ring_ext (hg : RingGenerating i) {f g : D ≃+* L} (h : ∀ a, f (i a) = g (i a)) :
    f = g := by
  let K := f.toRingHom.toNonUnitalRingHom.eqLocus g.toRingHom.toNonUnitalRingHom
  have hk : ⊤ ≤ K := by
    refine le_trans (show _ = ⊤ from hg).ge ?_
    apply NonUnitalSubring.closure_le.mpr
    rintro _ ⟨x,rfl⟩
    exact h _
  exact RingEquiv.ext (fun x => hk (NonUnitalSubring.mem_top _))

theorem rigid (hg : RingGenerating i) (hw : Witness i)
    {f g : Orientation D L} (h : ∀ a, theta f (i a) = theta g (i a)) : f = g := by
  obtain ⟨x,y,hx,hy⟩ := hw
  rcases f with f | f <;> rcases g with g | g
  · exact congrArg Sum.inl (ring_ext i hg fun a => congrArg Units.val (h a))
  · exact (incompatible f g hx hy (h x) (h y)).elim
  · exact (incompatible g f hx hy (h x).symm (h y).symm).elim
  · apply congrArg Sum.inr
    apply ring_ext i hg
    intro a
    have hh := congrArg Units.val (h a)
    rw [reverse,reverse,inv_inj] at hh
    exact unop_injective hh

theorem rigid_projective [Group.IsPerfect G] (hg : RingGenerating i) (hw : Witness i)
    {f g : Orientation D L} (h : ∀ a, project L (theta f (i a)) = project L (theta g (i a))) :
    f = g := by
  have he : (theta f).toMonoidHom.comp i = (theta g).toMonoidHom.comp i :=
    CentralKernel.lift_unique (project_central L).central h
  exact rigid i hg hw fun a => DFunLike.congr_fun he a

end Orientation
end
end FreeCenter
