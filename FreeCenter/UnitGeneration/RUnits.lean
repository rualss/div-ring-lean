module

public import FreeCenter.UnitGeneration.Transfer

/-! Generating the whole group of ring units with a second
conjugate in the other factor, `prop:Runits`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I)


namespace Root

variable {L} (F : L.Root) (j : ι)

def Sb (L : Limits I) (j : ι) : L.twins.Bˣ := umap L.twins.g (L.a j)*L.twins.s₁

theorem Sb_eq (L : Limits I) (j : ι) : L.twins.j₁ (Sb L j) = ringS L j := by
  rw [Sb,map_mul,L.twins.j_right]; rfl

theorem Sb_val : L.twins.Bunits (Sb L j) = F.squareZ j :=
  (congrArg L.twins.inR (Sb_eq L j)).trans (F.ringS_eq j)

include F in
theorem Sb_trans : Transcendental k (Sb L j : L.twins.B) := by
  apply (transcendental_map_iff L.twins.inB).mp
  have he : L.twins.inB (Sb L j) = ad (x L j) (L.twins.inA F.y) ^ 2 :=
    (congrArg Units.val (F.Sb_val j)).trans (Units.val_pow_eq_pow_val ..)
  rw [he]
  exact ((transcendental_map_iff (adAlg k (x L j))).mpr
    ((transcendental_map_iff L.twins.inA).mpr F.trans_y)).pow (by decide)

include F in
theorem second_root :
    ∃ (y : L.twins.Bˣ) (b J : L.twins.B), y^2 = Sb L j ∧ (y : L.twins.B) = b*(1+J) ∧
      L.twins.GB.Even b ∧ L.twins.GB.Odd J ∧ Transcendental k J := by
  let _ : Nonempty ι := ⟨j⟩
  have hx : L.twins.G.Even (x L j) :=
    ((show L.twins.G.Even (1 : L.twins.D) from L.twins.G.one).add L.twins.even_t).mul (L.twins.even_E _)
  let a := ad (x L j) (L.twins.inE F.α)
  let w := ad (x L j) (L.twins.inA F.J)
  have he : a*(1+w) = (F.Z j : L.twins.D) := by
    change _ = ad (x L j) (L.twins.inA F.y)
    rw [F.value,map_mul,map_add,map_one,map_mul,map_add,map_one]
    rfl
  have hs : (a*(1+w))^2 = L.twins.inB (Sb L j) := by
    rw [he,← Units.val_pow_eq_pow_val]
    exact congrArg Units.val (F.Sb_val j).symm
  exact RootTransfer.descend L.rich.grB L.twins.odd₁ (L.twins.trans₁ L.c_trans) (Sb L j) L.twins.inB L.twins.graded₁
    (hx.conj_even (L.twins.even_E _)) (hx.conj_odd (L.twins.graded₀.odd F.odd))
    ((transcendental_map_iff (adAlg k (x L j))).mpr
      ((transcendental_map_iff L.twins.inA).mpr F.trans)) hs

theorem ring_conjugate {y : L.twins.Bˣ} (hy : y^2 = Sb L j) :
    ∃ u : L.twins.Rˣ, MulAut.conj u F.ringY = L.twins.j₁ y := by
  let _ : Nonempty ι := ⟨j⟩
  have ht : Transcendental k (y : L.twins.B) := transcendental_of_pow (n := 2)
    (by rw [← Units.val_pow_eq_pow_val,hy]; exact F.Sb_trans j)
  obtain ⟨p,hp⟩ := L.rich.ecA.transcendental_conjugate F.trans_y
    ((transcendental_map_iff L.twins.f).mpr L.c_trans)
  obtain ⟨q,hq⟩ := L.rich.ecB.transcendental_conjugate
    ((transcendental_map_iff L.twins.g).mpr L.c_trans) ht
  have h₀ : MulAut.conj (L.twins.j₀ p) F.ringY = L.twins.j L.c := by
    have hh := congrArg L.twins.j₀ (show MulAut.conj p F.y = umap L.twins.f L.c from Units.ext hp)
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,L.twins.j_left] at hh
    exact hh
  have h₁ : MulAut.conj (L.twins.j₁ q) (L.twins.j L.c) = L.twins.j₁ y := by
    have hh := congrArg L.twins.j₁ (show MulAut.conj q (umap L.twins.g L.c) = y from Units.ext hq)
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,L.twins.j_right] at hh
    exact hh
  exact ⟨L.twins.j₁ q*L.twins.j₀ p,by rw [map_mul,MulAut.mul_apply,h₀,h₁]⟩

theorem ring_generators {y : L.twins.Bˣ} {b J : L.twins.B} (hy : y^2 = Sb L j)
    (he : (y : L.twins.B) = b*(1+J)) (hb : L.twins.GB.Even b) (ho : L.twins.GB.Odd J)
    (ht : Transcendental k J) :
    Subgroup.closure ({F.ringY,L.twins.j₁ y} : Set L.twins.Rˣ) = ⊤ := by
  let _ : Nonempty ι := ⟨j⟩
  let H := Subgroup.closure ({F.ringY,L.twins.j₁ y} : Set L.twins.Rˣ)
  have h₀ : F.ringY ∈ H := Subgroup.subset_closure (by simp)
  have h₁ : L.twins.j₁ y ∈ H := Subgroup.subset_closure (by simp)
  have hs : ringS L j ∈ H := by rw [← Sb_eq,← hy,map_pow]; exact H.pow_mem h₁ _
  obtain ⟨_,hc,ha⟩ := F.ring_contains j h₀ hs
  have hj : ∀ a : L.twins.Bˣ, L.twins.GB.Even a → L.twins.j₁ a ∈ H := by
    intro a h
    obtain ⟨u,rfl⟩ := umap_range_iff.mp
      (L.twins.even₁.symm ▸ (show (a : L.twins.B) ∈ L.twins.GB.even from h) :
        (a : L.twins.B) ∈ L.twins.g.toRingHom.fieldRange)
    rw [L.twins.j_right]; exact hc _
  apply L.twins.generates_units _ ha
  have hne : b ≠ 0 := left_ne_zero_of_mul (he ▸ y.ne_zero)
  let d := Units.mk0 _ hne
  let z := Units.mk0 _ ho.one_add_ne
  have hv : y = d*z := Units.ext he
  rw [hv,map_mul] at h₁
  have heq : H.comap L.twins.j₁ = ⊤ := L.rich.grB.quadratic_units ho ht (fun x hx => hj x hx)
    ⟨z,(H.mul_mem_cancel_left (hj d hb)).mp h₁,rfl⟩
  exact fun a => (show a ∈ H.comap L.twins.j₁ from heq.symm ▸ Subgroup.mem_top a)


theorem transferred_word {y : L.twins.Bˣ} (hy : y^2 = Sb L j) :
    WordRelation F.ringY (L.twins.j₁ y) := by
  have hh : L.twins.inR (L.twins.j₁ y) ^ 2 = F.Z j ^ 2 := by
    rw [← map_pow,← map_pow,hy,Sb_eq,F.ringS_eq]
    rfl
  have he := (F.word_relation j).1
  unfold WordRelation at he ⊢
  apply Units.map_injective (f := L.twins.ofR.toMonoidHom) L.twins.full.injective
  change L.twins.inR _ = L.twins.inR _
  rw [word_expand] at he ⊢
  rw [MulAut.conj_apply] at he ⊢
  simp only [map_mul,map_one,map_inv,map_pow,F.ringY_eq,hh]
  exact he

/-- `prop:Runits`, using the actual inclusion of B₁ in R. -/
theorem ring_units [Nonempty ι] :
    ∃ z : L.twins.Bˣ, (∃ h : L.twins.Rˣ, MulAut.conj h F.ringY = L.twins.j₁ z) ∧
      Subsemigroup.closure ({F.ringY,L.twins.j₁ z} : Set L.twins.Rˣ) = ⊤ := by
  let i := Classical.arbitrary ι
  obtain ⟨y,b,J,hy,he,hb,ho,ht⟩ := F.second_root i
  refine ⟨y,F.ring_conjugate i hy,?_⟩
  rw [(F.transferred_word i hy).closures.1,F.ring_generators i hy he hb ho ht]
  rfl

end Root
end Limits
end
end FreeCenter
