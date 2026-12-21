module

public import FreeCenter.Rows

/-! Simultaneous formal solutions to all full square systems, for
`base:cohn`. A request (A,b) has defining equations A v = b e,
where e is the one distinguished coordinate common to all requests. -/

@[expose] public section

namespace FreeCenter

open Matrix

/-- A square full system with one right-hand side. -/
structure Request (R : Type*) [Ring R] where
  n : Type
  [finite : Fintype n]
  A : Matrix n n R
  full : Full A
  b : n → R

attribute [instance] Request.finite

namespace Request

variable {R : Type*} [Ring R]

/-- A base coordinate and disjoint solution coordinates for each request. -/
abbrev Coord (R : Type*) [Ring R] := Option ((j : Request R) × j.n)

def tag (j : Request R) (a : j.n) : Coord R := some ⟨j, a⟩

@[simp] theorem tag_eq {j : Request R} {a b : j.n} : tag j a = tag j b ↔ a = b := by
  simp [tag]

theorem tag_ne {j l : Request R} (h : j ≠ l) (a : j.n) (b : l.n) :
    tag j a ≠ tag l b := by
  intro he
  exact h (congrArg Sigma.fst (Option.some.inj he))

open Classical in
noncomputable def axis (a : Coord R) : Coord R → R := fun b => if b = a then 1 else 0

/-- The j-th block of relations. Its own columns form j.A. -/
noncomputable def rel (j : Request R) : Matrix j.n (Coord R) R :=
  Matrix.of fun a => (∑ b, j.A a b • axis (tag j b)) - j.b a • axis none

@[simp] theorem rel_own (j : Request R) (a b : j.n) : rel j a (tag j b) = j.A a b := by
  classical
  simp [rel, Finset.sum_apply, axis, tag]

theorem rel_other {j l : Request R} (h : j ≠ l) (a : j.n) (b : l.n) :
    rel j a (tag l b) = 0 := by
  have he (c : j.n) : axis (tag j c) (tag l b) = 0 := ite_eq_right (tag_ne h.symm _ _)
  have he' : axis (none : Coord R) (tag l b) = 0 := ite_eq_right (by simp [tag])
  simp [rel, Finset.sum_apply, he, he']

/-- The ordinary row span of the chosen finite set of relations. -/
noncomputable def equations (s : Finset (Request R)) : Submodule R (Coord R → R) :=
  ⨆ j ∈ s, rowSpan (rel j)

def weight (s : Finset (Request R)) : ℕ := ∑ j ∈ s, Fintype.card j.n

theorem rel_le {s : Finset (Request R)} {j : Request R} (hj : j ∈ s) :
    rowSpan (rel j) ≤ equations s := le_iSup_of_le j (le_iSup_of_le hj le_rfl)

theorem equations_mono {s t : Finset (Request R)} (h : s ⊆ t) : equations s ≤ equations t :=
  iSup₂_le fun _ hj => rel_le (h hj)

@[simp] theorem equations_empty : equations (∅ : Finset (Request R)) = ⊥ := by simp [equations]

theorem equations_insert [DecidableEq (Request R)] (j : Request R) (s : Finset (Request R)) :
    equations (insert j s) = rowSpan (rel j) ⊔ equations s := by
  apply le_antisymm
  · refine iSup₂_le fun l hl => ?_
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact le_sup_left
    · exact (rel_le hl).trans le_sup_right
  · exact sup_le (rel_le (Finset.mem_insert_self _ _)) (equations_mono (Finset.subset_insert _ _))

/-- The optional extra row will show that the base vector survives. -/
noncomputable def extra (R : Type*) [Ring R] (withBase : Bool) : Submodule R (Coord R → R) :=
  if withBase then Submodule.span R {axis none} else ⊥

theorem vanishes_fresh (s : Finset (Request R)) (b : Bool) {l : Request R} (hl : l ∉ s)
    (a : l.n) {x : Coord R → R} (hx : x ∈ equations s ⊔ extra R b) :
    x (tag l a) = 0 := by
  let P := LinearMap.ker (LinearMap.proj (tag l a) : (Coord R → R) →ₗ[R] R)
  have h : equations s ⊔ extra R b ≤ P := by
    refine sup_le (iSup₂_le fun j hj => rowSpan_le.mpr fun i => ?_) ?_
    · exact rel_other (fun he : j = l => hl (he ▸ hj)) i a
    · cases b with
      | false => exact bot_le
      | true =>
        rw [extra, ite_eq_left rfl, Submodule.span_le, Set.singleton_subset_iff]
        change axis (none : Coord R) (tag l a) = 0
        simp [axis, tag]
  exact h hx

/-- A finite family of requests has a full minor on its own coordinates.
With the extra row and column e the same assertion holds, by triangularity. -/
theorem frame [Nontrivial R] (h : RankSplit R) (s : Finset (Request R)) (b : Bool) :
    ∃ (n : Type) (_ : Fintype n) (A : Matrix n (Coord R) R) (p : n → Coord R),
      Fintype.card n = weight s + b.toNat ∧ rowSpan A = equations s ⊔ extra R b ∧
        Full (A.submatrix id p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    cases b with
    | false =>
      refine ⟨Empty, inferInstance, 0, Empty.elim, by simp [weight], ?_, ?_⟩
      · simp [rowSpan, equations_empty, extra]
      · intro m _ _ _ _
        simp
    | true =>
      let A : Matrix Unit (Coord R) R := Matrix.of fun _ => axis none
      refine ⟨Unit, inferInstance, A, fun _ => none, by simp [weight], ?_, ?_⟩
      · have he : Set.range A.row = {axis none} := Set.range_const
        simp [rowSpan, extra, he]
      · have he : A.submatrix id (fun _ => none) = cell (1 : R) := by
          ext i j
          change axis (none : Coord R) none = 1
          simp [axis]
        rw [he]
        exact Full.scalar one_ne_zero
  | @insert j s hj ih =>
    obtain ⟨n, _, A, p, hc, hr, hp⟩ := ih
    let π : j.n ⊕ n → Coord R := Sum.elim (tag j) p
    refine ⟨j.n ⊕ n, inferInstance, fromRows (rel j) A, π, ?_, ?_, ?_⟩
    · rw [Fintype.card_sum, hc, weight, weight, Finset.sum_insert hj, add_assoc]
    · rw [rowSpan_fromRows, hr, equations_insert, sup_assoc]
    · have he : (fromRows (rel j) A).submatrix id π =
          fromBlocks j.A ((rel j).submatrix id p) 0 (A.submatrix id p) := by
        ext (a | a) (c | c)
        · exact rel_own j a c
        · rfl
        · exact vanishes_fresh s b hj c (hr ▸ row_mem A a)
        · rfl
      rw [he]
      exact j.full.upper h _ hp

end Request
end FreeCenter
