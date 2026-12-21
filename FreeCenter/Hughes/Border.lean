module

public import FreeCenter.Hughes.Linearize

/-! A simultaneous linear pencil testing invertibility of a whole
matrix of skew group expressions in `rem:L537`. -/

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

variable {n : Type} [Fintype n] [DecidableEq n]

def Realization (X : Matrix n n R) :=
  ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m)
    (M : Matrix m m R) (p : Matrix n m R) (q : Matrix m n R),
    (∀ i j, Pencil b (M i j)) ∧ (∀ i j, Pencil b (p i j)) ∧
    (∀ i j, Pencil b (q i j)) ∧ MatrixOutput (RingHom.id _) M p q X

namespace Realization

omit [Fintype n] [DecidableEq n] in
theorem zero : Realization b (0 : Matrix n n R) :=
  ⟨Unit,inferInstance,inferInstance,1,0,0,fun _ _ => Pencil.one b,fun _ _ => Pencil.zero b,
    fun _ _ => Pencil.zero b, MatrixOutput.zero (RingHom.id _) n⟩

omit [Fintype n] [DecidableEq n] in
theorem add {X Y : Matrix n n R} (hx : Realization b X) (hy : Realization b Y) :
    Realization b (X+Y) := by
  obtain ⟨m,_,_,M,p,q,ha,hp,hq,h⟩ := hx
  obtain ⟨l,_,_,N,r,s,hb,hr,hs,k⟩ := hy
  refine ⟨m ⊕ l,inferInstance,inferInstance,_,_,_,?_,?_,?_,h.add k⟩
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

theorem sum (f : n → Matrix n n R) (h : ∀ i, Realization b (f i)) :
    Realization b (∑ i, f i) := by
  induction (Finset.univ : Finset n) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero b
  | @insert i t hi ih => rw [Finset.sum_insert hi]; exact add b (h i) ih

omit [Fintype n] in
theorem single (x : R) (i j : n) : Realization b (Matrix.single i j x) := by
  obtain ⟨m,_,_,M,p,q,ha,hp,hq,h⟩ := Linearized.all b x
  refine ⟨m,inferInstance,inferInstance,_,_,_,ha,?_,?_,MatrixOutput.single h i j⟩
  · intro l k
    rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.single_apply]
    split
    · rw [one_mul]; exact hp _ _
    · rw [zero_mul]; exact Pencil.zero b
  · intro l k
    rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.single_apply]
    split
    · rw [mul_one]
      rcases hq l default with he|he
      · rw [he]; exact Pencil.zero b
      · rw [he]; exact Pencil.one b
    · rw [mul_zero]; exact Pencil.zero b

theorem all (X : Matrix n n R) : Realization b X := by
  rw [MatrixLinked.expand_single X]
  exact sum b _ fun i => sum b _ fun j => single b (X i j) i j

omit [Fintype n] [DecidableEq n] in
theorem transport {m : Type} [Fintype m] [DecidableEq m] {D : Type*} [Ring D]
    (f : R →+* D) {M : Matrix m m R} {p : Matrix n m R} {q : Matrix m n R}
    {X : Matrix n n R} (h : MatrixOutput (RingHom.id _) M p q X) :
    MatrixOutput f M p q (X.map f) := by
  obtain ⟨hu,v,hv,he⟩ := h
  change IsUnit M at hu
  change M * v = q at hv
  change p * v = X at he
  exact ⟨hu.map f.mapMatrix,v.map f,by rw [← Matrix.map_mul,hv],by rw [← Matrix.map_mul,he]⟩

/-- A single pencil that works for every evaluation. -/
theorem border (X : Matrix n n R) (D : Type u) [Ring D] (E : Type v) [Ring E]
    (f : R →+* D) (g : R →+* E) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (P : Matrix m m R),
      (∀ i j, Pencil b (P i j)) ∧ (IsUnit (P.map f) ↔ IsUnit (X.map f)) ∧
        (IsUnit (P.map g) ↔ IsUnit (X.map g)) := by
  obtain ⟨m,_,_,M,p,q,ha,hp,hq,h⟩ := all b X
  refine ⟨m ⊕ n,inferInstance,inferInstance,fromBlocks M q (-p) 0,?_,
    (transport f h).border,(transport g h).border⟩
  rintro (i|i) (j|j)
  · exact ha _ _
  · exact hq _ _
  · exact Pencil.neg b (hp _ _)
  · exact Pencil.zero b

end Realization
end Hughes
end
end FreeCenter
