module

public import FreeCenter.Stable.Result

/-! Locally dependent images over an arbitrary division ring.
Use this on the quotient by W in `lem:observe`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Independence

variable {K V U : Type*} [DivisionRing K] [AddCommGroup V] [AddCommGroup U]
    [Module K V] [Module K U]


theorem outside (h : ¬Module.Finite K U) (x : U) : ∃ y, y ∉ Submodule.span K ({x} : Set U) := by
  by_contra! h'
  apply h
  have ht : Submodule.span K ({x} : Set U) = ⊤ := top_unique (fun z _ => h' z)
  have := Module.Finite.span_of_finite K (Set.finite_singleton x)
  rw [ht] at this
  exact Module.Finite.of_surjective (⊤ : Submodule K U).subtype (fun y => ⟨⟨y,trivial⟩,rfl⟩)

theorem scalar_multiple {x y : U} (hx : x ≠ 0) (h : ¬ LinearIndependent K ![x,y]) :
    ∃ c : K, c • x = y := by
  rw [LinearIndependent.pair_iff' hx] at h
  exact not_forall_not.mp h

theorem parallel (h : ¬Module.Finite K U) (A B : V →ₗ[K] U) (hs : Function.Surjective A)
    (hd : ∀ v, ¬ LinearIndependent K ![A v,B v]) :
    ∃ c : K, ∀ v, B v = c • A v := by
  obtain ⟨z,hz⟩ := outside h 0
  obtain ⟨x,rfl⟩ := hs z
  have hx : A x ≠ 0 := fun he => hz (he.symm ▸ zero_mem _)
  obtain ⟨c,hc⟩ := scalar_multiple hx (hd x)
  have hi {y : V} (hy : LinearIndependent K ![A x,A y]) : B y = c • A y := by
    have hn : A y ≠ 0 := hy.ne_zero 1
    have ha : A (x+y) ≠ 0 := by
      intro he
      rw [map_add] at he
      exact one_ne_zero (hy.eq_zero_of_pair (s := 1) (t := 1) (by simpa using he)).1
    obtain ⟨d,hd'⟩ := scalar_multiple hn (hd y)
    obtain ⟨a,ha'⟩ := scalar_multiple ha (hd (x+y))
    rw [map_add,map_add,smul_add,← hc,← hd'] at ha'
    obtain ⟨he,hf⟩ := hy.eq_of_pair ha'
    rw [← hd',← hf,he]
  obtain ⟨w,hw⟩ := outside h (A x)
  obtain ⟨y,rfl⟩ := hs w
  have hy : LinearIndependent K ![A x,A y] := (LinearIndependent.pair_iff' hx).mpr
    (fun a h => hw (Submodule.mem_span_singleton.mpr ⟨a,h⟩))
  refine ⟨c,fun v => ?_⟩
  by_cases hv : LinearIndependent K ![A x,A v]
  · exact hi hv
  obtain ⟨t,ht⟩ := scalar_multiple hx hv
  have hvy : LinearIndependent K ![A x,A (v+y)] := by
    rw [map_add,LinearIndependent.pair_iff' hx]
    intro a ha
    apply (LinearIndependent.pair_iff' hx).mp hy (a-t)
    rw [sub_smul,ht,ha,add_sub_cancel_left]
  have he := hi hvy
  rw [map_add,map_add,smul_add,hi hy] at he
  exact add_right_cancel he

/-- Independence after taking the quotient by an arbitrary subspace. -/
def Mod (W : Submodule K V) (x y : V) :=
  LinearIndependent K ![W.mkQ x,W.mkQ y]

theorem mod_iff {W : Submodule K V} {x y : V} :
    Mod W x y ↔ ∀ a b : K, a • x + b • y ∈ W → a = 0 ∧ b = 0 := by
  rw [Mod,LinearIndependent.pair_iff]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  rw [← map_smul,← map_smul,← map_add]
  exact imp_congr (Submodule.Quotient.mk_eq_zero W) Iff.rfl

end Independence
end
end FreeCenter
