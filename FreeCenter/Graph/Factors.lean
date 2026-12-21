module

public import FreeCenter.Graph.Parameters

/-! The simple factor contains the full embedded projective group of E.
This also checks the assertion in the proof of `cor:continuum` at
lines 1245–1247. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Graph


namespace Example

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] {i : Index} (a : Example.{u} k C i)

theorem center : Subgroup.center a.H = ⊥ := by
  have := a.model.perfect
  apply (Subgroup.Normal.eq_bot_or_eq_top _).resolve_right
  intro he
  apply a.model.normally_Y.noncentral a.q a.onto
  rw [he]
  exact Subgroup.mem_top _

theorem kernel : (a.q.comp a.model.eUnits).ker = Subgroup.center a.model.Eˣ := by
  have := a.model.perfect
  rw [a.model.main.projective.1.center]
  apply le_antisymm
  · intro x hx
    by_contra hn
    apply (a.model.normal_E x hn).noncentral a.q a.onto
    rw [show a.q (a.model.eUnits x) = 1 from hx]
    exact Subgroup.one_mem _
  · intro x hx
    apply MonoidHom.mem_ker.mpr
    apply Subgroup.mem_bot.mp
    rw [← a.center,Subgroup.mem_center_iff]
    intro b
    obtain ⟨y,rfl⟩ := a.onto b
    rw [MonoidHom.comp_apply,← map_mul,← map_mul]
    apply congrArg a.q
    obtain ⟨t,ht⟩ := RingHom.mem_fieldRange.mp
      (show (x : a.model.E) ∈ (algebraMap k a.model.E).fieldRange from hx)
    apply Subtype.ext
    apply Units.ext
    change (y.val : a.D) * a.model.fields.inE x = a.model.fields.inE x * (y.val : a.D)
    rw [← ht,a.model.fields.inE.commutes,Algebra.commutes]

theorem contains : ∃ f : ProjectiveUnits a.model.E →* a.H, Function.Injective f := by
  let e := QuotientGroup.quotientMulEquivOfEq a.kernel.symm
  exact ⟨(QuotientGroup.kerLift _).comp e.toMonoidHom,
    (QuotientGroup.kerLift_injective _).comp e.injective⟩

theorem infinite : Infinite a.H := a.d.quotient_infinite a.q a.onto

theorem distinguishing (E : (i : Index) → Example.{u} k C i) :
    ∃ b : Set ℕ → Index, ∀ i j, i ≠ j →
      IsEmpty ((E (b i)).H ≃* (E (b j)).H) ∧ IsEmpty ((E (b i)).D ≃+* (E (b j)).D) := by
  let r (i j : Index) := Nonempty ((E j).H ≃* (E i).H) ∨ Nonempty ((E j).D ≃+* (E i).D)
  have hs : ∀ i j, r i j → r j i := by
    rintro i j (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact .inl ⟨e.symm⟩
    exact .inr ⟨e.symm⟩
  have hc (i : Index) : Set.Countable {j | r i j} := by
    have hg := Set.countable_range (recover (G := (E i).H))
    have hr := Set.countable_range (recover (G := (E i).model.N))
    refine ((hg.union hr).preimage (Subtype.val_injective (p := fun S => ¬ Enumerable S))).mono ?_
    rintro j (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact Or.inl ((E i).of_group (E j) e)
    exact Or.inr ((E i).of_ring (E j) e)
  obtain ⟨b,hb⟩ := avoid r hs hc
  exact ⟨b,fun i j h => ⟨⟨fun e => h (hb i j (.inl ⟨e.symm⟩))⟩,
    ⟨fun e => h (hb i j (.inr ⟨e.symm⟩))⟩⟩⟩

end Example
end Graph
end
end FreeCenter
