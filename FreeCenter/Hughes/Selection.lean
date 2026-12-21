module

public import FreeCenter.Hughes.Diameter
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.SDiff

/-! Selection of the terms for a strictly improving column pivot
over the skew group ring in `rem:L537`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


namespace TreeDistance

variable {G : Type*} [Group G] (T : TreeDistance G)

variable {n : Type*} (s : n → Finset G)

/-- All words contributed by one term of a column combination. -/
def touches (p : n × G) (x : G) : Prop := ∃ a ∈ s p.1, a * p.2 = x

/-- Two contributors from opposite parts. This is a necessary
condition on surviving coefficients when the whole sum is zero. -/
def meets (P Q : Finset (n × G)) (x : G) : Prop :=
  (∃ p ∈ Q, touches s p x) ∧ (∃ p ∈ P, p ∉ Q ∧ touches s p x)

theorem select (P : Finset (n × G)) (h : ∃ p ∈ P, (s p.1).Nonempty) :
    ∃ Q ⊆ P, ∃ p ∈ Q, (∀ q ∈ Q, q.1 = p.1 → q = p) ∧
      ∀ V : Finset G, (∀ x ∈ V, meets s P Q x) → T.cost V < T.cost (s p.1) := by
  classical
  let U := P.biUnion fun p => (s p.1).image fun a => (p,a*p.2)
  have mem (p) (x) : (p,x) ∈ U ↔ p ∈ P ∧ touches s p x := by
    unfold U
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨q,hq,hw⟩
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hw
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨hq,a,ha,rfl⟩
    · rintro ⟨hp,a,ha,rfl⟩
      exact ⟨p,hp,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  obtain ⟨p₀,hp₀,a₀,ha₀⟩ := h
  have hU : U.Nonempty := ⟨_,(mem p₀ _).mpr ⟨hp₀,a₀,ha₀,rfl⟩⟩
  obtain ⟨⟨p₁,z₁⟩,hp₁,hmax⟩ := Finset.exists_max_image U (fun r => T.d r.2 1) hU
  let V := U.filter fun r => T.d r.2 1 = T.d z₁ 1
  obtain ⟨⟨p,z⟩,hp,hcost⟩ := Finset.exists_max_image V (fun r => T.cost (s r.1.1))
    ⟨(p₁,z₁),Finset.mem_filter.mpr ⟨hp₁,rfl⟩⟩
  obtain ⟨hp,hz : T.d z 1 = T.d z₁ 1⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp,b,hb,hbz⟩ := (mem _ _).mp hp
  let c := T.cost (s p.1)
  let Q := P.filter fun q => ∀ x, touches s q x → T.d x z < c
  have maxD (q) (hq : q ∈ P) (x) (hx : touches s q x) : T.d x 1 ≤ T.d z 1 :=
    (hmax _ ((mem q x).mpr ⟨hq,hx⟩)).trans_eq hz.symm
  have hs : Q ⊆ P := Finset.filter_subset _ _
  have close (q) (hq : q ∈ Q) (x) (hx : touches s q x) : T.d x z < c :=
    (Finset.mem_filter.mp hq).2 x hx
  have addQ (q) (hq : q ∈ P) (x) (hx : touches s q x)
      (hxz : T.d x 1 = T.d z 1) (hx' : T.d x z < c) : q ∈ Q := by
    have hc : T.cost (s q.1) ≤ c := hcost (q,x)
      (Finset.mem_filter.mpr ⟨(mem _ _).mpr ⟨hq,hx⟩,hxz.trans hz⟩)
    apply Finset.mem_filter.mpr
    refine ⟨hq, fun y hy => ?_⟩
    have he : T.d y x < c := by
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨a',ha',rfl⟩ := hy
      rw [T.right]
      exact (T.lt_cost ha' ha).trans_le hc
    exact T.near (by rw [hxz]; exact maxD _ hq _ hy) hxz.ge he
      ((T.symm z x).trans_lt hx')
  have hpQ : p ∈ Q := addQ p hp z ⟨b,hb,hbz⟩ rfl
    (by rw [T.self]; exact Nat.zero_le _ |>.trans_lt (T.lt_cost hb hb))
  refine ⟨Q,hs,p,hpQ,?_,?_⟩
  · intro q hq he
    refine Prod.ext he (T.unique_shift (s := s p.1) ⟨b,hb⟩ ?_)
    intro x hx y hy
    have h₁ : touches s q (x*q.2) := ⟨x,he.symm ▸ hx,rfl⟩
    have h₂ : touches s p (y*p.2) := ⟨y,hy,rfl⟩
    exact T.near (maxD _ (hs hq) _ h₁) (maxD _ hp _ h₂)
      (close _ hq _ h₁) (close _ hpQ _ h₂)
  · intro A hA
    have hi (x) (hx : x ∈ A) : T.d x 1 < T.d z 1 ∧ T.d x z < c := by
      obtain ⟨⟨u,hu,hu'⟩,v,hv,hv',hv''⟩ := hA x hx
      have ht := close _ hu _ hu'
      exact ⟨lt_of_le_of_ne (maxD _ hv _ hv'') (fun he => hv' (addQ _ hv _ hv'' he ht)),ht⟩
    have hc : 0 < c := (Nat.zero_le _).trans_lt (T.lt_cost hb hb)
    apply (Finset.sup_lt_iff hc).mpr
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact T.interior (hi _ hx).1 (hi _ hy).1 (hi _ hx).2 (hi _ hy).2

end TreeDistance
end Hughes
end
end FreeCenter
