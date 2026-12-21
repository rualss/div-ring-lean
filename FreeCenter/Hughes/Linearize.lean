module

public import FreeCenter.Hughes.Pencil
public import FreeCenter.Specialization

/-! Linearize skew group entries by Schur complements, including
the inverse free generators, for `rem:L537`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


open SkewGroup
variable {G A : Type*} [Group G] [DivisionRing A] [MulSemiringAction G A]
  {ι : Type*} (b : FreeGroupBasis ι G)

local notation "R" => SkewMonoidAlgebra A G

open Matrix
local notation "sg" => SkewMonoidAlgebra.single

omit [MulSemiringAction G A] in
theorem Pencil.zero : Pencil b (0 : R) :=
  fun _ h => (h rfl).elim

omit [MulSemiringAction G A] in
theorem Pencil.single (g : G) (a : A) (hg : g = 1 ∨ g ∈ Set.range b) :
    Pencil b (sg g a) := by
  classical
  intro l hl
  have he : l = g := by
    by_contra hn
    rw [SkewMonoidAlgebra.coeff_single_apply,ite_eq_right hn] at hl
    exact hl rfl
  rwa [he]

omit [MulSemiringAction G A] in
theorem Pencil.one : Pencil b (1 : R) := Pencil.single b 1 1 (.inl rfl)

omit [MulSemiringAction G A] in
theorem Pencil.neg {x : R} (h : Pencil b x) : Pencil b (-x) := by
  intro g hg
  rw [SkewMonoidAlgebra.coeff_neg,neg_apply,neg_ne_zero] at hg
  exact h _ hg

/-- Only zeros and ones in the input column, allowing a product
to use the original pencil degree. -/
def Linearized (x : R) :=
  ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m)
    (M : Matrix m m R) (p : Matrix Unit m R) (q : Matrix m Unit R),
    (∀ i j, Pencil b (M i j)) ∧ (∀ i j, Pencil b (p i j)) ∧
    (∀ i j, q i j = 0 ∨ q i j = 1) ∧ Outputs (RingHom.id _) M p q x

namespace Linearized

theorem scalar {x : R} (hx : Pencil b x) : Linearized b x :=
  ⟨Unit,inferInstance,inferInstance,1,cell x,1,fun _ _ => Pencil.one b,fun _ _ => hx,
    fun _ _ => .inr rfl,Outputs.scalar (RingHom.id _) x⟩

theorem add {x y : R} (hx : Linearized b x) (hy : Linearized b y) : Linearized b (x+y) := by
  obtain ⟨m,_,_,M,p,q,ha,hp,hq,h⟩ := hx
  obtain ⟨n,_,_,N,r,s,hb,hr,hs,k⟩ := hy
  refine ⟨m ⊕ n,inferInstance,inferInstance,_,_,_,?_,?_,?_,h.add k⟩
  · rintro (i|i) (j|j)
    · exact ha i j
    · exact Pencil.zero b
    · exact Pencil.zero b
    · exact hb i j
  · rintro i (j|j)
    · exact hp i j
    · exact hr i j
  · rintro (i|i) j
    · exact hq i j
    · exact hs i j

theorem mul {x y : R} (hx : Linearized b x) (hy : Linearized b y) : Linearized b (x*y) := by
  obtain ⟨m,_,_,M,p,q,ha,hp,hq,h⟩ := hx
  obtain ⟨n,_,_,N,r,s,hb,hr,hs,k⟩ := hy
  refine ⟨m ⊕ n,inferInstance,inferInstance,_,_,_,?_,?_,?_,h.mul k⟩
  · rintro (i|i) (j|j)
    · exact ha i j
    · change Pencil b (-(q*r) i j)
      apply Pencil.neg
      rw [Matrix.mul_apply,Fintype.sum_unique]
      rcases hq i default with he|he
      · rw [he,zero_mul]; exact Pencil.zero b
      · rw [he,one_mul]; exact hr _ _
    · exact Pencil.zero b
    · exact hb i j
  · rintro i (j|j)
    · exact hp i j
    · exact Pencil.zero b
  · rintro (i|i) j
    · exact .inl rfl
    · exact hs i j

theorem inverse {x y : R} (hx : Pencil b x) (hu : IsUnit x) (he : x*y = 1) :
    Linearized b y := by
  have h := (Outputs.scalar (RingHom.id _) x).inv_of_unit hu he
  refine ⟨Unit ⊕ Unit,inferInstance,inferInstance,_,_,_,?_,?_,?_,h⟩
  · rintro (_|_) (_|_)
    · exact Pencil.one b
    · exact Pencil.one b
    · exact Pencil.neg b hx
    · exact Pencil.zero b
  · rintro _ (_|_)
    · exact Pencil.zero b
    · exact Pencil.one b
  · rintro (_|_) _
    · exact .inl rfl
    · exact .inr rfl

theorem generator (i : ι) : Linearized b (sg (b i) (1 : A)) :=
  scalar b (Pencil.single b _ _ (.inr ⟨i,rfl⟩))

theorem inverse_generator (i : ι) : Linearized b (sg (b i)⁻¹ (1 : A)) := by
  apply inverse b (Pencil.single b (b i) 1 (.inr ⟨i,rfl⟩))
  · exact (Group.isUnit (b i)).map (SkewMonoidAlgebra.of A G)
  rw [SkewMonoidAlgebra.single_mul_single,smul_one,mul_one,mul_inv_cancel,
    SkewMonoidAlgebra.single_one_one]

theorem group (g : G) : Linearized b (sg g (1 : A)) := by
  rw [← b.repr.symm_apply_apply g]
  generalize b.repr g = u
  induction u using FreeGroup.induction_on with
  | one => rw [map_one]; exact scalar b (Pencil.one b)
  | of i => exact generator b i
  | inv_of i _ => rw [map_inv]; exact inverse_generator b i
  | mul x y hx hy =>
    have h := mul b hx hy
    rwa [SkewMonoidAlgebra.single_mul_single,smul_one,mul_one,← map_mul] at h

theorem all (x : R) : Linearized b x := by
  induction x using SkewMonoidAlgebra.induction_on' with
  | single g a =>
    have h := mul b (scalar b (Pencil.single b 1 a (.inl rfl))) (group b g)
    rwa [SkewMonoidAlgebra.single_mul_single,one_smul,mul_one,one_mul] at h
  | add _ _ h k => exact add b h k

end Linearized
end Hughes
end
end FreeCenter
