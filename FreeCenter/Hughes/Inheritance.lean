module

public import FreeCenter.Hughes.Independence
public import FreeCenter.Hughes.Order

/-! Hughes freeness is inherited by invariant coefficient division
subrings (`rem:L537`), and reflected by division ring embeddings. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


open SkewGroup

variable {G A D : Type*} [Group G] [DivisionRing A] [DivisionRing D]
    [MulSemiringAction G A]
local notation "R" => SkewMonoidAlgebra A G

variable {B E : Type*} [DivisionRing B] [DivisionRing E] [MulSemiringAction G B]

theorem HughesFree.restrict {f : SkewMonoidAlgebra B G →+* D} (h : HughesFree f)
    (i : A →+* B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a) :
    HughesFree (f.comp (extendMap i hi)) := by
  let j := f.comp (extendMap i hi)
  have he (g : G) : (shifts j g : D) = (shifts f g : D) := by
    rw [shift_apply,shift_apply,RingHom.comp_apply,extend_single,map_one]
  intro H g hg s v hv hv'
  apply h H g hg s v
  · have hl : piece j H ≤ piece f H := by
      apply Subfield.closure_mono
      rintro _ (⟨a,rfl⟩|⟨l,hl,rfl⟩)
      · exact .inl ⟨i a,by rw [constants_apply,constants_apply,RingHom.comp_apply,extend_single]⟩
      exact .inr ⟨l,hl,(he l).symm⟩
    exact fun a ha => hl (hv a ha)
  rwa [← he]

theorem HughesFree.reflect {f : R →+* D} (j : D →+* E)
    (h : HughesFree (j.comp f)) : HughesFree f := by
  intro H g hg s v hv he
  have hm (x) (hx : x ∈ piece f H) : j x ∈ piece (j.comp f) H := by
    rw [← piece_ring] at hx ⊢
    have hh : j x ∈ (Subfield.closure (Set.range (f.comp (fromSubgroup A H)))).map j :=
      Subfield.mem_map.mpr ⟨x,hx,rfl⟩
    rw [RingHom.map_field_closure,← Set.range_comp] at hh
    exact hh
  have hz : ∀ n : ℤ, j ((shifts f g : D)^n) = (shifts (j.comp f) g : E)^n :=
    fun n => map_zpow₀ j _ _
  have hh := h H g hg s (fun a => j (v a)) (fun a ha => hm _ (hv a ha))
  have hr : ∀ a ∈ s, j (v a) = 0 := by
    apply hh
    rcases he with he | he
    · left
      simpa only [map_sum,map_mul,hz,map_zero] using congrArg j he
    · right
      simpa only [map_sum,map_mul,hz,map_zero] using congrArg j he
  exact fun a ha => (map_eq_zero_iff j j.injective).mp (hr a ha)

theorem ordered_embedding (A : Type u) (G : Type v) [DivisionRing A] [Group G]
    [IsFreeGroup G] [MulSemiringAction G A] :
    ∃ (F : Type (max u v)) (_ : DivisionRing F) (i : SkewMonoidAlgebra A G →+* F),
      Function.Injective i ∧ HughesFree i := by
  obtain ⟨_,_,_⟩ := Magnus.biorder G
  exact ⟨MN.Series G A,inferInstance,MN.inc A G,MN.inc_injective,MN.hughes⟩

end Hughes
end
end FreeCenter
