module

public import FreeCenter.LocalFractions
public import Mathlib.RingTheory.Localization.FractionRing

/-! The scope of `rem:full`, lines 287–288. In the commutative
case the ordinary fraction field is universal for specializations,
including specializations with noncommutative target. -/

@[expose] public section

namespace FreeCenter

universe u v w

namespace CommFractions

variable {R : Type u} [CommRing R] {K : Type w} [DivisionRing K] (j : R →+* K)
    {x y : K} {a b c d : R}

theorem addition (hx : x*j b = j a) (hy : y*j d = j c) :
    (x+y)*j (b*d) = j (a*d+c*b) := by
  rw [add_mul,map_add,map_mul j b d,← mul_assoc,hx,← map_mul j a d,← map_mul j b d,
    mul_comm b d,map_mul j d b,← mul_assoc,hy,← map_mul]

theorem multiplication (hx : x*j b = j a) (hy : y*j d = j c) :
    (x*y)*j (b*d) = j (a*c) := by
  rw [mul_comm b d,map_mul,← mul_assoc,mul_assoc x y,hy,mul_assoc,← map_mul,
    mul_comm c b,map_mul,← mul_assoc,hx,map_mul]

theorem cancellation (hx : x*j b = j a) (hb : j b ≠ 0) (hy : y*j d = j c) (hd : j d ≠ 0)
    (he : a*d = c*b) : x = y := by
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  rw [← mul_assoc,hx,← map_mul,he,← map_mul,mul_comm b d,map_mul j d b]
  rw [← mul_assoc,hy,map_mul]

/-- Bare universality by specialization makes sense also for
commutative domains that do not admit full-matrix fractions. -/
theorem universal (R : Type u) [CommRing R] (F : Type v) [Field F]
    [Algebra R F] [IsFractionRing R F] : UniversalFraction (algebraMap R F) := by
  let i := algebraMap R F
  have hi := IsFractionRing.injective R F
  refine ⟨hi,?_,?_⟩
  · apply top_unique
    intro x _
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
    exact div_mem (Subfield.subset_closure ⟨a,rfl⟩) (Subfield.subset_closure ⟨b,rfl⟩)
  intro L _ j _
  let S := fun x y => ∃ a b : R, j b ≠ 0 ∧ x*i b = i a ∧ y*j b = j a
  suffices ∃ P : Specialization i j, ∀ x y, P.Rel x y ↔ S x y from ⟨this.choose⟩
  refine Specialization.of_relation S ?_ ?_ ?_ ?_ ?_ ?_
  · intro r
    exact ⟨r,1,by simp,by simp,by simp⟩
  · rintro x y z ⟨a,b,hb,hx,hy⟩ ⟨c,d,hd,hu,hz⟩
    apply cancellation j hy hb hz hd
    apply hi
    change i (a*d) = i (c*b)
    rw [map_mul,map_mul,← hx,← hu,mul_assoc,mul_assoc,← map_mul,← map_mul,mul_comm b d]
  · rintro x y ⟨a,b,hb,hx,hy⟩
    exact ⟨-a,b,hb,by rw [neg_mul,hx,map_neg],by rw [neg_mul,hy,map_neg]⟩
  · rintro x y z t ⟨a,b,hb,hx,hy⟩ ⟨c,d,hd,hz,ht⟩
    exact ⟨_,_,by rw [map_mul]; exact mul_ne_zero hb hd,addition i hx hz,addition j hy ht⟩
  · rintro x y z t ⟨a,b,hb,hx,hy⟩ ⟨c,d,hd,hz,ht⟩
    exact ⟨_,_,by rw [map_mul]; exact mul_ne_zero hb hd,
      multiplication i hx hz,multiplication j hy ht⟩
  · rintro x y ⟨a,b,hb,hx,hy⟩ hn
    have ha : j a ≠ 0 := hy ▸ mul_ne_zero hn hb
    have hxa : x ≠ 0 := by
      intro h
      rw [h,zero_mul] at hx
      exact ha ((congrArg j (hi ((map_zero i).trans hx)).symm).trans (map_zero j))
    exact ⟨b,a,ha,by rw [← hx,inv_mul_cancel_left₀ hxa],by rw [← hy,inv_mul_cancel_left₀ hn]⟩

end CommFractions
end FreeCenter
