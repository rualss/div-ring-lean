module

public import FreeCenter.UnitGeneration.OddFactors

/-! Generation by the even units and one odd translate, `lem:Bunits`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {A : Type u} [DivisionRing A] [Algebra k A]
  {D : Type*} [DivisionRing D] [Algebra k D]

/-- Membership of the value of an ambient element in a subgroup
of units. The witness carries the nonvanishing proof. -/
def UnitValue (S : Subgroup Aˣ) (x : A) : Prop := ∃ u ∈ S, (u : A) = x

namespace UnitValue

variable {S : Subgroup Aˣ} {x y : A}

theorem mul (hx : UnitValue S x) (hy : UnitValue S y) : UnitValue S (x*y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨_,S.mul_mem ha hb,rfl⟩

theorem inv (hx : UnitValue S x) : UnitValue S x⁻¹ := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨_,S.inv_mem ha,Units.val_inv_eq_inv_val _⟩

theorem ne (hx : UnitValue S x) : x ≠ 0 := by
  obtain ⟨a,_,rfl⟩ := hx
  exact a.ne_zero

theorem of_unit {a : Aˣ} : UnitValue S (a : A) ↔ a ∈ S :=
  ⟨fun ⟨b,hb,h⟩ => (Units.ext h : b = a) ▸ hb,fun h => ⟨_,h,rfl⟩⟩

theorem even {G : Grading A} (h : unitsOf G.even ≤ S) (hx : G.Even x) (hn : x ≠ 0) :
    UnitValue S x := ⟨Units.mk0 x hn,h hx,rfl⟩

end UnitValue

namespace GradedEC

variable {G : Grading A} (h : GradedEC k G) {J : A}
    (ho : G.Odd J) (ht : Transcendental k J) {S : Subgroup Aˣ}
    (he : unitsOf G.even ≤ S) (hj : UnitValue S (1+J))

include h ho ht he hj in
theorem one_plus_odd {z : A} (hz : G.Odd z) : UnitValue S (1+z) := by
  obtain ⟨a,b,d,ha,hb,hd,hu⟩ := OddFactors.descend h hz ho ht
  have hn := hz.one_add_ne
  rw [← hu] at hn ⊢
  have hn' := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have han := left_ne_zero_of_mul (left_ne_zero_of_mul hn')
  exact ((((UnitValue.even he ha han).mul hj).mul
    (UnitValue.even he hb (right_ne_zero_of_mul hn'))).mul hj).mul
      (UnitValue.even he hd (right_ne_zero_of_mul hn))

include h ho ht he hj in
theorem quadratic_units : S = ⊤ := by
  have hv := fun {z : A} (hz : G.Odd z) => h.one_plus_odd ho ht he hj hz
  apply top_unique
  intro u _
  obtain ⟨⟨a,b⟩,⟨ha,hb,hu⟩,_⟩ := G.parts u
  change a+b = (u : A) at hu
  apply UnitValue.of_unit.mp
  rw [← hu]
  by_cases hn : a = 0
  · rw [hn,zero_add] at hu ⊢
    have ht := (hv hb).mul (hv hb.inv).inv
    have heq : (1+b)*(1+b⁻¹)⁻¹ = b := by
      rw [mul_inv_eq_iff_eq_mul₀ hb.inv.one_add_ne,mul_add,mul_one,
        mul_inv_cancel₀ (hu ▸ u.ne_zero),add_comm]
    rwa [heq] at ht
  · have hh := (UnitValue.even he ha hn).mul (hv (ha.inv.mul_odd hb))
    rwa [mul_add,mul_one,mul_inv_cancel_left₀ hn] at hh

include h ho ht in
/-- `lem:Bunits`, with the even subgroup taken inside the given
division ring. -/
theorem bunits :
    Subgroup.closure (insert (Units.mk0 (1+J) ho.one_add_ne) (unitsOf G.even : Set Aˣ)) = ⊤ :=
  h.quadratic_units ho ht (fun _ hx => Subgroup.subset_closure (Or.inr hx))
    ⟨_,Subgroup.subset_closure (Set.mem_insert _ _),rfl⟩

omit [Algebra k D] in
include h ho ht in
theorem bunits_map {f : Aˣ →* Dˣ} {S : Subgroup Dˣ}
    (hu : ∀ a : Aˣ, G.Even a → f a ∈ S)
    (hj : f (Units.mk0 (1+J) ho.one_add_ne) ∈ S) (a : Aˣ) : f a ∈ S := by
  have hh : S.comap f = ⊤ := h.quadratic_units ho ht (fun x hx => hu x hx)
    ⟨Units.mk0 _ ho.one_add_ne,hj,rfl⟩
  exact (show a ∈ S.comap f by rw [hh]; exact Subgroup.mem_top _)

end GradedEC
end
end FreeCenter
