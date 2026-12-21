module

public import FreeCenter.Graph.Quotient

/-! The common-centralizer formula and the independence property,
`rem:L1181`. Only the multiplication symbol of the group is used. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Graph


open FirstOrder

inductive ProductSymbol : ℕ → Type
  | mul : ProductSymbol 2

def language : Language where
  Functions := ProductSymbol
  Relations _ := Empty

instance groupStructure (G : Type*) [Group G] : language.Structure G where
  funMap f x := by
    change ProductSymbol _ at f
    cases f
    exact x 0 * x 1
  RelMap r _ := Empty.elim r

def commuting {n : ℕ} (a b : Bool ⊕ Fin n) : language.BoundedFormula Bool n :=
  let v := Language.Term.var (L := language)
  let m : language.Functions 2 := ProductSymbol.mul
  .equal (m.apply₂ (v a) (v b)) (m.apply₂ (v b) (v a))

/-- ∀h, (hx = xh ∧ hy = yh) → ∀w, hw = wh. -/
def formula : language.Formula Bool :=
  .all (.imp (commuting (.inr 0) (.inl false) ⊓ commuting (.inr 0) (.inl true))
    (.all (commuting (.inr 0) (.inr 1))))

variable {G : Type*} [Group G]

def realizes (x y : G) : Prop := formula.Realize (fun b => if b then y else x)

theorem realizes_iff (x y : G) : realizes x y ↔
    ∀ a : G, (a*x = x*a ∧ a*y = y*a) → ∀ b : G, a*b = b*a := by
  unfold realizes formula Language.Formula.Realize
  rw [Language.BoundedFormula.realize_all]
  apply forall_congr'
  intro a
  rw [Language.BoundedFormula.realize_imp,Language.BoundedFormula.realize_inf]
  rfl

theorem formula_iff (x y : G) : realizes x y ↔
    Subgroup.centralizer ({x,y} : Set G) = Subgroup.center G := by
  rw [realizes_iff]
  constructor
  · intro h
    apply le_antisymm _ (Subgroup.center_le_centralizer _)
    intro a ha
    apply Subgroup.mem_center_iff.mpr
    intro b
    exact (h a ⟨(Subgroup.mem_centralizer_iff.mp ha _ (Set.mem_insert _ _)).symm,
      (Subgroup.mem_centralizer_iff.mp ha _ (Or.inr rfl)).symm⟩ b).symm
  · intro h a ha b
    have he : a ∈ Subgroup.centralizer ({x,y} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ (rfl | h)
      · exact ha.1.symm
      obtain rfl := Set.mem_singleton_iff.mp h
      exact ha.2.symm
    rw [h] at he
    exact (Subgroup.mem_center_iff.mp he b).symm

/-- The same sequence realizes all finite binary patterns in every
proper quotient. -/
theorem Data.independence {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] {S : Set ℕ}
    {M : Model.{u} k C} (d : Data S M) [Nontrivial G] (f : M.N →* G)
    (hf : Function.Surjective f) :
    ∃ a : ℕ ↪ G, ∀ U : Set ℕ, U.Finite → ∀ V ⊆ U, ∃ b : G,
      ∀ i ∈ U, realizes (a i) b ↔ i ∈ V := by
  let p := fun n : ℕ => seq n
  have hp : Function.Injective p := fun _ _ he => Int.ofNat_injective (Sum.inl.inj he)
  let e := fun n => f (d.first (p n))
  have hi : Function.Injective e := fun _ _ he => hp (Sum.inl.inj
    (d.quotient_injective f hf (a₁ := .inl _) (a₂ := .inl _) he))
  refine ⟨⟨e,hi⟩,?_⟩
  intro U hu V hv
  obtain ⟨j,_,hj⟩ := extension S _ (hu.image p) (p '' V) (Set.image_mono hv) 0
  refine ⟨f (d.second j),fun i hi => ?_⟩
  rw [formula_iff]
  exact (d.centralizer_iff f hf (.inl (p i)) (.inr j)).trans
    ((hj _ ⟨i,hi,rfl⟩).1.trans hp.mem_set_image)

end Graph
end
end FreeCenter
