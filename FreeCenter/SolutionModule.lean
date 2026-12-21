module

public import FreeCenter.Dependence
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! A nonzero left module on which every full square matrix acts
bijectively, used to construct the fraction ring for `base:cohn`. -/

@[expose] public section

namespace FreeCenter

open Matrix

variable {R : Type*} [Ring R] {n m : Type} [Fintype n] [Fintype m]

/-- Matrix action on a column of elements of an arbitrary left module.
It is additive, and need not be R-linear. -/
def act (A : Matrix n m R) {M : Type*} [AddCommGroup M] [Module R M] :
    (m → M) →+ (n → M) :=
  AddMonoidHom.mk' (fun v i => ∑ j, A i j • v j) (by
    intro x y
    funext a
    simp [smul_add, Finset.sum_add_distrib])

omit [Fintype n] in
theorem act_apply (A : Matrix n m R) {M : Type*} [AddCommGroup M] [Module R M]
    (v : m → M) (i : n) : act A v i = ∑ j, A i j • v j := rfl

namespace Request

variable [Nontrivial R] (h : RankSplit R)

abbrev Space := (Coord R → R) ⧸ relations h

noncomputable def base : Space h := (relations h).mkQ (axis none)

noncomputable def solution (j : Request R) (a : j.n) : Space h :=
  (relations h).mkQ (axis (tag j a))

theorem base_ne_zero : base h ≠ 0 :=
  fun he => axis_notMem h ((Submodule.Quotient.mk_eq_zero _).mp he)

theorem solution_eq (j : Request R) (a : j.n) :
    act j.A (solution h j) a = j.b a • base h := by
  have he := (Submodule.Quotient.mk_eq_zero (relations h)).mpr (rel_mem h j a)
  change (relations h).mkQ ((∑ b, j.A a b • axis (tag j b)) - j.b a • axis none) = 0 at he
  rw [map_sub, sub_eq_zero, map_sum, map_smul] at he
  simp only [map_smul] at he
  exact he

omit [Fintype n] in
theorem act_quotient (A : Matrix n m R) (X : Matrix m (Coord R) R) (a : n) :
    act A ((relations h).mkQ ∘ X.row) a = (relations h).mkQ ((A * X).row a) := by
  have he : (A * X).row a = Matrix.vecMul (A.row a) X := rfl
  rw [he, Matrix.vecMul_eq_sum, map_sum, act_apply]
  exact Finset.sum_congr rfl fun _ _ => (map_smul _ _ _).symm

/-- All full matrices act injectively on the quotient. -/
theorem act_injective {A : Matrix n n R} (ha : Full A) :
    Function.Injective (act A (M := Space h)) := by
  have kernel (v : n → Space h) (hv : act A v = 0) : v = 0 := by
    choose x hx using fun i => (relations h).mkQ_surjective (v i)
    let X := Matrix.of x
    have he : (relations h).mkQ ∘ X.row = v := funext hx
    have h₁ : rowSpan (A * X) ≤ relations h := by
      rw [rowSpan_le]
      intro a
      rw [← Submodule.Quotient.mk_eq_zero]
      change (relations h).mkQ _ = _
      rw [← act_quotient, he, hv]; rfl
    have h₂ := rowSpan_le.mp (saturated h ha X h₁)
    rw [← he]
    exact funext fun a => (Submodule.Quotient.mk_eq_zero _).mpr (h₂ a)
  intro x y he
  exact sub_eq_zero.mp (kernel (x - y) (by rw [map_sub, he, sub_self]))

/-- Any two solution tuples occur in a third one. Use the block diagonal
system and uniqueness on the quotient. -/
theorem common_solution (j l : Request R) :
    ∃ k : Request R, Set.range (solution h j) ⊆ Set.range (solution h k) ∧
      Set.range (solution h l) ⊆ Set.range (solution h k) := by
  let k : Request R :=
    ⟨j.n ⊕ l.n, fromBlocks j.A 0 0 l.A, j.full.upper h 0 l.full,
      Sum.elim j.b l.b⟩
  have he : Sum.elim (solution h j) (solution h l) = solution h k := by
    apply act_injective h k.full
    funext a
    rw [solution_eq]
    cases a with
    | inl a =>
      change act (fromBlocks j.A 0 0 l.A) _ (Sum.inl a) = j.b a • base h
      rw [act_apply, Fintype.sum_sum_type]
      simpa only [act_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
        add_zero, Sum.elim_inl] using solution_eq h j a
    | inr a =>
      change act (fromBlocks j.A 0 0 l.A) _ (Sum.inr a) = l.b a • base h
      rw [act_apply, Fintype.sum_sum_type]
      simpa only [act_apply, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
        zero_add, Sum.elim_inr] using solution_eq h l a
  refine ⟨k, ?_, ?_⟩ <;> rw [← he]
  · rintro _ ⟨a, rfl⟩
    exact ⟨Sum.inl a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨Sum.inr a, rfl⟩

/-- For this submodule surjectivity is obtained using another request. -/
noncomputable def spanSolution (j : Request R) := Submodule.span R (Set.range (solution h j))

theorem directed_solutions : Directed (· ≤ ·) (spanSolution h) := by
  intro j l
  obtain ⟨k, hk, hk'⟩ := common_solution h j l
  exact ⟨k, Submodule.span_mono hk, Submodule.span_mono hk'⟩

def scalarRequest (R : Type*) [Ring R] [Nontrivial R] : Request R :=
  ⟨Unit, cell (1 : R), Full.scalar one_ne_zero, fun _ => 1⟩

noncomputable def space : Submodule R (Space h) := ⨆ j, spanSolution h j

theorem solution_mem (j : Request R) (a : j.n) : solution h j a ∈ space h :=
  (le_iSup (spanSolution h) j) (Submodule.subset_span ⟨a, rfl⟩)

theorem base_mem : base h ∈ space h := by
  let j := scalarRequest R
  have he : solution h j () = base h := by
    have ht := solution_eq h j ()
    change (∑ a : Unit, cell (1 : R) () a • solution h j a) = (1 : R) • base h at ht
    rw [Fintype.sum_unique] at ht
    exact (one_smul R (solution h j ())).symm.trans (ht.trans (one_smul _ _))
  rw [← he]
  exact solution_mem h j _

theorem space_nontrivial : Nontrivial (space h) :=
  ⟨⟨⟨_, base_mem h⟩, 0, fun he => base_ne_zero h (congrArg Subtype.val he)⟩⟩

theorem finite_common {s : Set (Space h)} (hs : s.Finite) (he : s ⊆ space h) :
    ∃ j, s ⊆ spanSolution h j := by
  have : Nonempty (Request R) := ⟨scalarRequest R⟩
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨scalarRequest R, Set.empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨l, hl⟩ := ih ((Set.subset_insert x s).trans he)
    obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed _ (directed_solutions h)).mp
      (he (Set.mem_insert _ _))
    obtain ⟨k, hk, hk'⟩ := directed_solutions h j l
    exact ⟨k, Set.insert_subset (hk hj) (fun _ hx => hk' (hl hx))⟩

omit [Fintype n] in
theorem act_val (A : Matrix n m R) (v : m → space h) (a : n) :
    ((act A (M := space h) v a : space h) : Space h) = act A (fun b => (v b : Space h)) a := by
  rw [act_apply, act_apply, Submodule.coe_sum]
  rfl

/-- Solve AY = C v by requesting the block system
[A, −C ; 0, B] with right side [0 ; b] e, where Bv = b e.
The lower part of its formal solution coincides with v by injectivity. -/
theorem solve_on_tuple {A : Matrix n n R} (ha : Full A)
    (j : Request R) (C : Matrix n j.n R) :
    ∃ y : n → space h, ∀ a, ((act A (M := space h) y a : space h) : Space h) = act C (solution h j) a := by
  let k : Request R :=
    ⟨n ⊕ j.n, fromBlocks A (-C) 0 j.A, ha.upper h _ j.full, Sum.elim 0 j.b⟩
  let w := solution h k
  have he : w ∘ Sum.inr = solution h j := by
    apply act_injective h j.full
    funext a
    rw [solution_eq]
    have ht := solution_eq h k (Sum.inr a)
    change act (fromBlocks A (-C) 0 j.A) w (Sum.inr a) = j.b a • base h at ht
    rw [act_apply, Fintype.sum_sum_type] at ht
    simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_smul,
      Finset.sum_const_zero, zero_add] at ht
    exact ht
  refine ⟨fun a => ⟨w (Sum.inl a), solution_mem h k _⟩, fun a => ?_⟩
  rw [act_val, ← he]
  have ht := solution_eq h k (Sum.inl a)
  change act (fromBlocks A (-C) 0 j.A) w (Sum.inl a) = (0 : R) • base h at ht
  rw [act_apply, Fintype.sum_sum_type] at ht
  simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib,
    zero_smul, ← sub_eq_add_neg, sub_eq_zero] at ht
  exact ht

/-- Full systems on the solution submodule are bijective. -/
theorem act_bijective {A : Matrix n n R} (ha : Full A) :
    Function.Bijective (act A (M := space h)) := by
  constructor
  · intro y z he
    have hc : (fun a => (y a : Space h)) = (fun a => (z a : Space h)) := by
      apply act_injective h ha
      funext a
      rw [← act_val, ← act_val, he]
    exact funext fun a => Subtype.ext (congrFun hc a)
  · intro x
    obtain ⟨j, hj⟩ := finite_common h (Set.finite_range (fun a => (x a : Space h)))
      (by rintro _ ⟨a, rfl⟩; exact (x a).prop)
    have hrep (a : n) : ∃ c : j.n → R, ∑ b, c b • solution h j b = (x a : Space h) :=
      (Submodule.mem_span_range_iff_exists_fun R).mp (hj ⟨a, rfl⟩)
    choose c hc using hrep
    obtain ⟨y, hy⟩ := solve_on_tuple h ha j (Matrix.of c)
    exact ⟨y, funext fun a => Subtype.ext ((hy a).trans (hc a))⟩

/-- The nonzero representation of R into the endomorphisms of its
solution module inverts all full matrices. The endomorphisms are
ℤ-linear since left multiplication is not generally R-linear. -/
theorem inverts : InvertsFull (Module.toModuleEnd ℤ (S := R) (space h)) := by
  intro n _ _ A ha
  rw [← isUnit_map_iff (endVecRingEquivMatrixEnd n ℤ (space h)).symm,
    Module.End.isUnit_iff]
  exact act_bijective h ha

end Request
end FreeCenter
