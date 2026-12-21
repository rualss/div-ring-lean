module

public import FreeCenter.Units.Shear

/-! Independent tuples and their translates by a nonscalar unit,
`thm:units`, Step 2. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Independence

variable {K V U : Type*} [DivisionRing K] [AddCommGroup V] [AddCommGroup U]
    [Module K V] [Module K U]


variable {n : ℕ}

def Joint (W : Submodule K V) (x y : Fin n → V) :=
  ∀ a b : Fin n → K, (∑ i, a i • x i) + (∑ i, b i • y i) ∈ W →
    ∀ i, a i = 0 ∧ b i = 0

def Together (K : Type*) [DivisionRing K] [Module K V] (x y : Fin n → V) :=
  LinearIndependent K (Sum.elim x y)

variable {W : Submodule K V} {x y : Fin n → V}

theorem Together.swap (h : Together K x y) : Together K y x := by
  unfold Together
  convert h.comp (Equiv.sumComm _ _) (Equiv.sumComm _ _).injective using 1
  funext i
  cases i <;> rfl

theorem Joint.together (h : Joint (⊥ : Submodule K V) x y) : Together K x y := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  rw [Fintype.sum_sum_type] at hf
  have he := h (f ∘ Sum.inl) (f ∘ Sum.inr) (by exact hf)
  cases i with
  | inl i => exact (he i).1
  | inr i => exact (he i).2

theorem spanSum (x : Fin n → V) (a : Fin n → K) :
    (∑ i, a i • x i) ∈ Submodule.span K (Set.range x) :=
  Submodule.sum_smul_mem _ a fun i _ => Submodule.subset_span ⟨i,rfl⟩

theorem Joint.add_pair (h : Joint W x y) {v w : V}
    (hi : Mod (W ⊔ Submodule.span K (Set.range x) ⊔ Submodule.span K (Set.range y)) v w) :
    Joint W (Fin.cons v x) (Fin.cons w y) := by
  intro a b hab
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun i => b i • _)] at hab
  simp only [Fin.cons_zero,Fin.cons_succ] at hab
  rw [add_add_add_comm] at hab
  have he := mod_iff.mp hi (a 0) (b 0)
  have hc : a 0 = 0 ∧ b 0 = 0 := by
    apply he
    have hh := Submodule.mem_sup_left (T := Submodule.span K (Set.range y))
      (Submodule.mem_sup_left (T := Submodule.span K (Set.range x)) hab)
    have hz := add_mem (Submodule.mem_sup_left (S := W ⊔ Submodule.span K (Set.range x))
      (T := Submodule.span K (Set.range y)) (Submodule.mem_sup_right (spanSum x (a ∘ Fin.succ))))
      (Submodule.mem_sup_right (spanSum y (b ∘ Fin.succ)))
    simpa only [Function.comp_apply,add_sub_cancel_right] using sub_mem hh hz
  rw [hc.1,hc.2,zero_smul,zero_smul,zero_add,zero_add] at hab
  intro i
  cases i using Fin.cases with
  | zero => exact hc
  | succ i => exact h (a ∘ Fin.succ) (b ∘ Fin.succ) hab i

theorem repeated (f : V → V) (hf : ∀ W : Submodule K V, Module.Finite K W →
    ∃ v, Mod W v (f v)) (W : Submodule K V) [Module.Finite K W] (n : ℕ) :
    ∃ t : Fin n → V, Joint W t (f ∘ t) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    have := Module.Finite.span_of_finite K (Set.finite_range t)
    have := Module.Finite.span_of_finite K (Set.finite_range (f ∘ t))
    obtain ⟨v,hv⟩ := hf (W ⊔ Submodule.span K (Set.range t) ⊔
      Submodule.span K (Set.range (f ∘ t))) inferInstance
    refine ⟨Fin.cons v t,?_⟩
    rw [show f ∘ Fin.cons v t = Fin.cons (f v) (f ∘ t) by
      funext i; cases i using Fin.cases <;> simp]
    exact ht.add_pair hv

theorem Joint.auxiliary {y z : Fin n → V} (h : Joint W y z) (hx : LinearIndependent K x)
    (hi : Submodule.span K (Set.range x) ≤ W) : Together K x y := by
  apply Joint.together
  intro a b he i
  change _ = 0 at he
  have hb (j) : b j = 0 := by
    have hm : ∑ l, b l • y l ∈ W := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact neg_mem (hi (spanSum _ _))
    exact (h b 0 (by simpa using hm) j).1
  refine ⟨Fintype.linearIndependent_iff.mp hx a ?_ i,hb i⟩
  simpa [hb] using he

end Independence
end
end FreeCenter
