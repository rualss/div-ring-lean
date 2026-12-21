module

public import FreeCenter.Countability
public import FreeCenter.Graph.Selection
public import FreeCenter.Graph.SimpleFactor

/-! Four parameters determine the input set in any nontrivial image.
Thus each fixed countable target accounts for only countably many
inputs, as needed in `cor:continuum`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Graph


variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] {S : Set ℕ}
    {M : Model.{u} k C}

def recover {G : Type*} [Group G] (p : G × G × G × G) : Set ℕ :=
  {n | PositivePair (MulAut.conj (MulAut.conj (p.1 ^ n) p.2.1) p.2.2.1) p.2.2.2}

theorem Data.recoverable (d : Data S M) {H : Type*} [Group H] [Nontrivial H]
    (f : M.N →* H) (hf : Function.Surjective f) : S ∈ Set.range (recover (G := H)) := by
  obtain ⟨w,hw⟩ := d.motion
  refine ⟨(f (M.eUnits w),f (M.eUnits (d.p (seq 0))),f M.Y,f (d.second star)),?_⟩
  ext n
  have he := (d.positive_iff f hf (.inl (seq n)) (.inr star)).trans (encoded S n)
  change PositivePair (f (d.first (seq n))) (f (d.second star)) ↔ n ∈ S at he
  rw [d.first_eq,d.powers hw,MulAut.conj_apply,MulAut.conj_apply] at he
  simp only [map_mul,map_inv,map_pow] at he
  exact he

theorem model_countable (M : Model.{u} k C) : Countable M.D := by
  have : Countable M.A := M.L.countableD₀
  have : Countable M.B := M.L.countableD₁
  exact M.fields.countable_D

def derived {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    commutator G ≃* commutator H :=
  (e.subgroupMap _).trans (MulEquiv.subgroupCongr <| by
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr e.surjective]
    rfl)

/-- A family with its simple factors, before thinning by isomorphism. -/
structure Example (k C : Type*) [Field k] [DivisionRing C] [Algebra k C] (i : Index) where
  model : Model.{u,_,_,0} k C
  scheduled : model.Scheduled
  d : Data i.val model
  K : Subgroup model.N
  [normal : K.Normal]
  proper : K ≠ ⊤
  simple : IsSimpleGroup (model.N ⧸ K)

attribute [instance] Example.normal

namespace Example

variable {i j : Index} (a : Example.{u} k C i) (b : Example.{u} k C j)

abbrev H := a.model.N ⧸ a.K
abbrev D := a.model.D

instance simple_factor : IsSimpleGroup a.H := a.simple

def q : a.model.N →* a.H := QuotientGroup.mk' a.K
theorem onto : Function.Surjective a.q := QuotientGroup.mk'_surjective _

theorem generates (t : a.model.ι) :
    PositivePair (a.q a.model.Y) (a.q (a.model.Z t)) :=
  (a.model.pair t).image _ a.onto

instance countable_H : Countable a.H :=
  countable_of_positive_pair (a.generates (Classical.arbitrary _))

instance countable_D : Countable a.D := model_countable a.model

theorem of_group (e : b.H ≃* a.H) : j.val ∈ Set.range (recover (G := a.H)) :=
  b.d.recoverable (e.toMonoidHom.comp b.q) (e.surjective.comp b.onto)

theorem of_ring (e : b.D ≃+* a.D) : j.val ∈ Set.range (recover (G := a.model.N)) := by
  have := a.model.nontrivial_N
  let f := derived (Units.mapEquiv e.toMulEquiv)
  exact b.d.recoverable f.toMonoidHom f.surjective

end Example

end Graph
end
end FreeCenter
