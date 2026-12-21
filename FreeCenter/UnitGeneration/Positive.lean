module

public import FreeCenter.UnitGeneration.Extraction

/-! Generating the kernel by the two prescribed conjugates and the
ring by Y and S, `prop:posgen`, lines 986–998. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

theorem lift_positive {G K : Type*} [Group G] [Group K] (f : G →* K)
    {X : Set G} {a : K} (ha : a ∈ Subsemigroup.closure (f '' X)) :
    ∃ b ∈ Subsemigroup.closure X, f b = a := by
  induction ha using Subsemigroup.closure_induction with
  | mem x hx =>
    obtain ⟨b,hb,rfl⟩ := hx
    exact ⟨_,Subsemigroup.subset_closure hb,rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    exact ⟨a*b,mul_mem ha hb,map_mul ..⟩

namespace Limits

variable (L : Limits I)


namespace Root

variable {L} (F : L.Root) (j : ι)

variable {H : Subgroup L.twins.Dˣ}

include j in
theorem contains_A (hy : F.Y ∈ H) (he : ∀ a, L.twins.inU a ∈ H) (x) : L.twins.Aunits x ∈ H := by
  let _ : Nonempty ι := ⟨j⟩
  apply L.twins.from_A L.rich F.odd F.trans he _ x
  have hh : UnitValue H (L.twins.inA F.y) := ⟨F.Y,hy,rfl⟩
  rw [F.value,map_mul,map_add,map_one] at hh
  have hi := (UnitValue.of_unit.mpr (he F.α)).inv.mul hh
  have e : (L.twins.inU F.α : L.twins.D) = L.twins.inA (L.B₀.inc F.α) := rfl
  rw [← e,inv_mul_cancel_left₀ (L.twins.inU F.α).ne_zero] at hi
  exact hi

theorem from_square (hy : F.Y ∈ H) (hs : F.squareZ j ∈ H) :
    L.twins.tD ∈ H ∧ (∀ a, L.twins.inU a ∈ H) ∧ (∀ x, L.twins.Aunits x ∈ H) := by
  obtain ⟨ht,h₀,hu,hb⟩ := F.get_core j hy hs
  have he := L.core j ht h₀ hu hb
  exact ⟨ht,he,F.contains_A j hy he⟩

theorem conjugateY : MulAut.conj L.twins.u F.Y =
    MulAut.conj (L.twins.inU (L.r j))⁻¹ (F.Z j) := by
  rw [Z,x, (F.identities j).1.eq,← MulAut.mul_apply,← map_mul,inv_mul_cancel_left]

theorem get_uE (hy : F.Y ∈ H) (hz : F.Z j ∈ H) :
    ∀ x, L.twins.uE x ∈ H := by
  have hs : F.squareZ j ∈ H := H.pow_mem hz 2
  obtain ⟨ht,h₀,hu,hb⟩ := F.get_core j hy hs
  have he := L.core j ht h₀ hu hb
  have hy' : MulAut.conj L.twins.u F.Y ∈ H := by
    rw [F.conjugateY j]
    exact conj_mem_of_mem (inv_mem (he _)) hz
  have hb' : MulAut.conj L.twins.u (L.twins.inU (L.beta j)) ∈ H := by
    rw [MulAut.conj_apply,(F.identities j).2.2.1.mul_inv_cancel]
    exact hb
  apply L.core j (H := H.comap (MulAut.conj L.twins.u).toMonoidHom) _ _ _ hb'
  · change MulAut.conj L.twins.u L.twins.tD ∈ H
    rw [MulAut.conj_apply,L.twins.u_t.mul_inv_cancel]
    exact ht
  · change MulAut.conj L.twins.u L.twins.sD ∈ H
    rw [L.twins.u_s]
    exact mul_mem ht h₀
  · change MulAut.conj L.twins.u (L.twins.inU (L.parameters j)) ∈ H
    rw [← F.inD,MulAut.conj_apply F.Y,map_mul,map_mul,map_inv]
    exact mul_mem (mul_mem hy' hb') (inv_mem hy')

theorem subgroup (hy : F.Y ∈ H) (hz : F.Z j ∈ H) : L.twins.N ≤ H := by
  let _ : Nonempty ι := ⟨j⟩
  obtain ⟨_,he,ha⟩ := F.from_square j hy (H.pow_mem hz 2)
  have hue := F.get_uE j hy hz
  have hy' : MulAut.conj L.twins.u F.Y ∈ H := by
    rw [F.conjugateY j]
    exact conj_mem_of_mem (inv_mem (he _)) hz
  have hau := F.contains_A j (H := H.comap (MulAut.conj L.twins.u).toMonoidHom) hy' hue
  have h₁ : UnitValue H (1+L.twins.inB L.twins.s₁) := by
    rw [L.twins.s₁_val,← L.twins.u_s,← ad_unit,← map_one (ad L.twins.u),← map_add,← UnitValue.comap]
    let a := Units.mk0 _ L.twins.odd₀.one_add_ne
    exact ⟨_,hau a,by
      change L.twins.inA (1+L.twins.s₀) = _
      rw [map_add,map_one]; rfl⟩
  exact (L.twins.contains_pieces_iff L.rich).mpr ⟨ha,L.twins.from_B L.rich L.twins.odd₁
    (L.twins.trans₁ L.c_trans) he h₁,hue⟩

theorem in_N : F.Y ∈ L.twins.N ∧ F.Z j ∈ L.twins.N := by
  let _ : Nonempty ι := ⟨j⟩
  have hy := L.twins.contains_A L.rich F.y
  exact ⟨hy,Subgroup.Normal.conj_mem _ hy (x L j)⟩

theorem positive :
    Subsemigroup.closure ({F.Y,F.Z j} : Set L.twins.Dˣ) = L.twins.N.toSubmonoid.toSubsemigroup := by
  have hh : Subgroup.closure ({F.Y,F.Z j} : Set L.twins.Dˣ) = L.twins.N := by
    apply le_antisymm
    · rw [Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff]
      exact F.in_N j
    · exact F.subgroup j (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  rw [(F.word_relation j).2.1,hh]

def ringY := L.twins.j₀ F.y
def ringS (L : Limits I) (j : ι) := L.twins.j (L.a j)*L.twins.s'

theorem ringY_eq : L.twins.inR F.ringY = F.Y := rfl

theorem ringS_eq : L.twins.inR (ringS L j) = F.squareZ j := by
  rw [ringS,← L.twins.ts,map_mul,map_mul,L.twins.inU_R,(F.identities j).2.2.2.2.1,mul_assoc]
  rfl

theorem ring_contains {K : Subgroup L.twins.Rˣ} (hy : F.ringY ∈ K) (hs : ringS L j ∈ K) :
    L.twins.t ∈ K ∧ (∀ a, L.twins.j a ∈ K) ∧ ∀ x, L.twins.j₀ x ∈ K := by
  have hv : ∀ x, L.twins.inR x ∈ K.map L.twins.inR ↔ x ∈ K := fun x =>
    Subgroup.mem_map_iff_mem (Units.map_injective (f := L.twins.ofR.toMonoidHom) L.twins.full.injective)
  obtain ⟨ht,he,ha⟩ := F.from_square j (H := K.map L.twins.inR)
    ⟨_,hy,F.ringY_eq⟩ ⟨_,hs,F.ringS_eq j⟩
  exact ⟨(hv _).mp ht,fun a => (hv _).mp (he a),fun x => (hv _).mp (ha x)⟩

theorem ring_generation :
    NonUnitalSubring.closure ({(F.ringY : L.twins.R),(ringS L j : L.twins.R)} : Set L.twins.R) = ⊤ := by
  let K := Subgroup.closure ({F.ringY,ringS L j} : Set L.twins.Rˣ)
  let A := NonUnitalSubring.closure ({(F.ringY : L.twins.R),(ringS L j : L.twins.R)} : Set L.twins.R)
  have hi : Function.Injective L.twins.inR :=
    Units.map_injective (f := L.twins.ofR.toMonoidHom) L.twins.full.injective
  have hm (x : L.twins.Rˣ) (hx : x ∈ K) : (x : L.twins.R) ∈ A := by
    have hh : L.twins.inR x ∈ Subgroup.closure ({F.Y,F.squareZ j} : Set L.twins.Dˣ) := by
      have := Subgroup.mem_map_of_mem L.twins.inR hx
      rw [show K = _ from rfl,MonoidHom.map_closure,Set.image_pair,F.ringY_eq,F.ringS_eq j] at this
      exact this
    have hp : L.twins.inR x ∈ Subsemigroup.closure ({F.Y,F.squareZ j} : Set L.twins.Dˣ) := by
      rw [(F.word_relation j).2.2]; exact hh
    rw [← F.ringY_eq,← F.ringS_eq j,← Set.image_pair] at hp
    obtain ⟨y,hy,he⟩ := lift_positive L.twins.inR hp
    rw [← hi he]
    clear he
    induction hy using Subsemigroup.closure_induction with
    | mem a ha =>
      rcases ha with rfl | ha
      · exact NonUnitalSubring.subset_closure (by simp)
      obtain rfl := Set.mem_singleton_iff.mp ha
      exact NonUnitalSubring.subset_closure (by simp)
    | mul a b _ _ ha hb => exact mul_mem ha hb
  obtain ⟨ht,_,ha⟩ := F.ring_contains j (K := K) (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp))
  apply top_unique
  intro x _
  refine L.twins.R_induct (C := fun z => z ∈ A) ?_ (hm _ ht) (fun _ _ => add_mem)
    (fun _ _ => mul_mem) x
  intro a
  by_cases hn : a = 0
  · rw [hn,map_zero]; exact zero_mem _
  exact hm _ (ha (Units.mk0 a hn))

end Root
end Limits
end
end FreeCenter
