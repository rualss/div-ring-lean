module

public import FreeCenter.Results

/-! A concrete coded countable bipartite graph satisfying
`aux:graph` and the graph clauses of `thm:graph`(a). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Graph


/-- Both parts use a disjoint copy of the same countable type. -/
abbrev Side := ℤ ⊕ (ℕ × Finset ℕ)
abbrev Vertex := Side ⊕ Side

def level : Side → ℕ
  | .inl _ => 0
  | .inr p => p.1 + 1

def bits : Side → Finset ℕ
  | .inl _ => ∅
  | .inr p => p.2

def code := (Countable.exists_injective_nat Side).choose
theorem code_inj : Function.Injective code := (Countable.exists_injective_nat Side).choose_spec

variable (S : Set ℕ)

def seq (i : ℤ) : Side := .inl i
def star : Side := .inl 0

def initial : Side → Side → Prop
  | .inl i, .inl j => 0 ≤ i ∧ j = 0 ∧ i.toNat ∈ S
  | _, _ => False

def edge (i j : Side) : Prop :=
  if level i = 0 ∧ level j = 0 then initial S i j
  else if level i < level j then code i ∈ bits j else code j ∈ bits i

def Adj : Vertex → Vertex → Prop
  | .inl i,.inr j => edge S i j
  | .inr j,.inl i => edge S i j
  | _,_ => False

theorem encoded (n : ℕ) : edge S (seq n) star ↔ n ∈ S := by
  simp [edge,seq,star,initial,level]

theorem symmetric (x y) : Adj S x y ↔ Adj S y x := by cases x <;> cases y <;> rfl

theorem later {i j : Side} (h : level i < level j) :
    (edge S i j ↔ code i ∈ bits j) ∧ (edge S j i ↔ code i ∈ bits j) := by
  have hn : level j ≠ 0 := by omega
  simp only [edge,hn,and_false,false_and,↓reduceIte,h,not_lt_of_ge h.le, and_self]

/-- At every finite pattern, a witness can be taken past any bound. -/
theorem extension (A : Set Side) (ha : A.Finite) (B : Set Side) (hb : B ⊆ A) (d : ℕ) :
    ∃ j, d < level j ∧ ∀ i ∈ A, (edge S i j ↔ i ∈ B) ∧ (edge S j i ↔ i ∈ B) := by
  classical
  obtain ⟨m,hm⟩ := (ha.image level).bddAbove
  let j : Side := .inr (max m d, ((ha.subset hb).image code).toFinset)
  have hl : level j = max m d + 1 := rfl
  refine ⟨j,by omega,?_⟩
  intro i hi
  have he : level i ≤ m := hm ⟨_,hi,rfl⟩
  obtain ⟨h,h'⟩ := later S (i := i) (j := j) (by omega)
  rw [h,h',and_self]
  exact (Set.Finite.mem_toFinset _).trans code_inj.mem_set_image

theorem separated {x y : Vertex} (h : x ≠ y) : ∃ z, Adj S x z ∧ ¬ Adj S y z := by
  obtain ⟨a,_,ha⟩ := extension S {x.elim id id,y.elim id id}
    ((Set.finite_singleton _).insert _) {x.elim id id} (by simp) 0
  have hx := ha (x.elim id id) (by simp)
  have hy := ha (y.elim id id) (by simp)
  rcases x with x | x <;> rcases y with y | y
  · exact ⟨.inr a,hx.1.mpr rfl,fun he => h (congrArg Sum.inl (hy.1.mp he).symm)⟩
  · exact ⟨.inr a,hx.1.mpr rfl,id⟩
  · exact ⟨.inl a,hx.2.mpr rfl,id⟩
  · exact ⟨.inl a,hx.2.mpr rfl,fun he => h (congrArg Sum.inr (hy.2.mp he).symm)⟩

section Universal

open Classical

def past (r : ℕ → ℕ → Prop) (n : ℕ) (f : ∀ i, i < n → Side) : Side :=
  .inr (n, (Finset.univ.filter (fun i : Fin n => r i.val n)).image (fun i : Fin n => code (f i i.isLt)))

def copy (r : ℕ → ℕ → Prop) : ℕ → Side := Nat.strongRec (motive := fun _ => Side) (past r)

theorem copy_eq (r n) : copy r n = past r n (fun i _ => copy r i) := Nat.strongRec_eq _ _

theorem copy_level (r n) : level (copy r n) = n+1 := by rw [copy_eq]; rfl

theorem copy_inj (r) : Function.Injective (copy r) := by
  intro m n h
  have := congrArg level h
  rwa [copy_level,copy_level,Nat.succ_inj] at this

theorem copy_order (r : ℕ → ℕ → Prop) (m n) (h : m < n) :
    (edge S (copy r m) (copy r n) ↔ r m n) ∧ (edge S (copy r n) (copy r m) ↔ r m n) := by
  obtain ⟨h₁,h₂⟩ := later S (i := copy r m) (j := copy r n) (by rw [copy_level,copy_level];omega)
  rw [h₁,h₂,and_self,copy_eq r n]
  simp only [past,bits, Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,he⟩
    exact (copy_inj r (code_inj he)).symm ▸ hi
  exact fun hr => ⟨⟨m,h⟩,hr,rfl⟩

/-- All countable bipartite graphs, with no restriction on the two
cardinalities, embed by part-preserving induced maps. -/
theorem universal {A B : Type*} [Countable A] [Countable B] (R : A → B → Prop) :
    ∃ (f : A ↪ Side) (g : B ↪ Side), ∀ i j, edge S (f i) (g j) ↔ R i j := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (A ⊕ B)
  let r (m n) := ∃ i j, R i j ∧ ((e (.inl i) = m ∧ e (.inr j) = n) ∨
    (e (.inl i) = n ∧ e (.inr j) = m))
  let f : A ↪ Side := ⟨copy r ∘ e ∘ Sum.inl,(copy_inj r).comp (he.comp Sum.inl_injective)⟩
  let g : B ↪ Side := ⟨copy r ∘ e ∘ Sum.inr,(copy_inj r).comp (he.comp Sum.inr_injective)⟩
  refine ⟨f,g,?_⟩
  intro i j
  change edge S (copy r (e (.inl i))) (copy r (e (.inr j))) ↔ _
  rcases lt_or_gt_of_ne (show e (.inl i) ≠ e (.inr j) from fun h => by cases he h) with h | h
  · rw [(copy_order S r _ _ h).1]
    simp [r,he.eq_iff]
  · rw [(copy_order S r _ _ h).2]
    simp [r,he.eq_iff]

end Universal

end Graph
end
end FreeCenter
