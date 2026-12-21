module

public import FreeCenter.Alternating.Units

/-! Explicit left and right bases on the very same alternating words,
including the empty word, `lem:amalgam`. -/

@[expose] public section

namespace FreeCenter

open Amalgam MulOpposite

universe u v w

noncomputable section

namespace Alternating

variable {E : Type u} {R : Type v} [DivisionRing E] [Ring R] [Nontrivial R]
  (T : Alternating E R)

variable {n m : ℕ} {i : Bool} {x y : R}

abbrev Index := Option (ℕ × Bool)

def length : Index → ℕ
  | none => 0
  | some (n,_) => n+1

def last : Index → Bool
  | none => false
  | some (_,j) => j

def basisWord (j : Index) := T.word (length j) (last j)

theorem other_mem {p q : Index} (h : length p ≤ length q) (hn : p ≠ q) :
    T.basisWord p ∈ T.ending (length q) (!last q) := by
  rcases h.lt_or_eq with h | h
  · exact T.lower h _ (T.word_height _ _).1
  rcases p with _ | ⟨m,a⟩ <;> rcases q with _ | ⟨n,b⟩ <;> simp only [length] at h
  · contradiction
  · omega
  · omega
  have he : m = n := by omega
  subst m
  have hh : a = !b := by cases a <;> cases b <;> first | rfl | exact False.elim (hn rfl)
  subst a
  exact T.word_end n (!b)

theorem independent (s : Finset Index) (c : Index → E)
    (h : ∑ p ∈ s, T.basisWord p * T.base (c p) = 0) : ∀ p ∈ s, c p = 0 := by
  classical
  intro p hp
  by_contra hn
  let t := s.filter (fun q => c q ≠ 0)
  obtain ⟨q,hq,hm⟩ := t.exists_max_image length ⟨p,Finset.mem_filter.mpr ⟨hp,hn⟩⟩
  have he : ∑ j ∈ t, T.basisWord j * T.base (c j) = 0 := by
    refine Eq.trans (Finset.sum_filter_of_ne ?_) h
    intro l _ hl hx
    exact hl (by rw [hx,map_zero,mul_zero])
  rw [← Finset.add_sum_erase _ _ hq,add_eq_zero_iff_eq_neg] at he
  apply (Finset.mem_filter.mp hq).2
  apply T.coeff_zero (n := length q) (i := last q)
  rw [← basisWord,he]
  apply neg_mem
  apply AddSubgroup.sum_mem
  intro j hj
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  exact T.preserve (T.other_mem (hm j hj) hne) (T.base_mem _ _)

/-- The induction also works for an arbitrary additive subgroup
containing the right monomials. -/
theorem spans (S : AddSubgroup R) (h : ∀ p a, T.basisWord p * T.base a ∈ S) (x : R) :
    x ∈ S := by
  have hw (n i a) : T.word n i * T.base a ∈ S := by
    cases n with
    | zero => exact h none a
    | succ n => exact h (some (n,i)) a
  obtain ⟨n,hx⟩ := T.finite x
  induction n generalizing x with
  | zero =>
    rw [layer_zero] at hx
    obtain ⟨a,rfl⟩ := T.as_base hx
    simpa only [word,one_mul] using hw 0 false a
  | succ n ih =>
    obtain ⟨a,ha⟩ := T.peel _ false x hx
    obtain ⟨b,hb⟩ := T.peel_last ha
    have hh := add_mem (add_mem (ih _ hb) (hw (n+1) (!false) b)) (hw (n+1) false a)
    simpa only [sub_add_cancel] using hh

def moveWord : ℕ → Bool → E ≃+* E
  | 0,_ => RingEquiv.refl E
  | n+1,i => (T.φ i).trans (moveWord n (!i))

omit [Nontrivial R] in
theorem move_word (n i) (a : E) :
    T.word n i * T.base a = T.base (T.moveWord n i a) * T.word n i := by
  induction n generalizing i a with
  | zero => rw [word,one_mul,mul_one]; rfl
  | succ n ih =>
    rw [word,mul_assoc,exchange,← mul_assoc,ih,mul_assoc]
    rfl

def action (j : Index) := T.moveWord (length j) (last j)

omit [Nontrivial R] in
theorem move_basis (p a) : T.basisWord p * T.base a = T.base (T.action p a) * T.basisWord p :=
  T.move_word _ _ _

omit [Nontrivial R] in
theorem move_symm (p a) : T.base a * T.basisWord p = T.basisWord p * T.base ((T.action p).symm a) := by
  rw [move_basis, RingEquiv.apply_symm_apply]

@[instance_reducible] def leftModule : Module E R := Module.compHom R T.base

theorem right_basis :
    let _ := T.scalar
    ∃ b : Module.Basis Index Eᵐᵒᵖ R, ∀ j, b j = T.basisWord j := by
  let _ := T.scalar
  have hi : LinearIndependent Eᵐᵒᵖ T.basisWord := by
    apply linearIndependent_iff'.mpr
    intro s c h p hp
    exact unop_injective (T.independent s (fun j => (c j).unop) h p hp)
  have hs : ⊤ ≤ Submodule.span Eᵐᵒᵖ (Set.range T.basisWord) := by
    intro x _
    let S := Submodule.span Eᵐᵒᵖ (Set.range T.basisWord)
    exact T.spans S.toAddSubgroup (fun p a => S.smul_mem (op a) (Submodule.subset_span ⟨p,rfl⟩)) x
  exact ⟨Module.Basis.mk hi hs, fun p => congrFun (Module.Basis.coe_mk hi hs) p⟩

theorem left_basis :
    let _ := T.leftModule
    ∃ b : Module.Basis Index E R, ∀ j, b j = T.basisWord j := by
  let _ := T.leftModule
  have hi : LinearIndependent E T.basisWord := by
    apply linearIndependent_iff'.mpr
    intro s c h p hp
    change ∑ j ∈ s, T.base (c j) * T.basisWord j = 0 at h
    simp only [move_symm] at h
    exact (map_eq_zero_iff _ (T.action p).symm.injective).mp
      (T.independent s (fun j => (T.action j).symm (c j)) h p hp)
  have hs : ⊤ ≤ Submodule.span E (Set.range T.basisWord) := by
    intro x _
    let S := Submodule.span E (Set.range T.basisWord)
    apply T.spans S.toAddSubgroup _ x
    intro p a
    rw [move_basis]
    exact S.smul_mem (T.action p a) (Submodule.subset_span ⟨p,rfl⟩)
  exact ⟨Module.Basis.mk hi hs, fun p => congrFun (Module.Basis.coe_mk hi hs) p⟩

end Alternating
end
end FreeCenter
