module

public import FreeCenter.Tree.Colors

/-! The quotient of a normal subgroup acts on the two coset spaces.
The stabilizer test applies to the scalar quotient in `thm:units`(c),
`base:free-tree`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace CosetTree

open SimpleGraph

variable {G : Type u} [Group G] (A B : Subgroup G)


def perm : G →* Equiv.Perm (Vertex A B) where
  toFun g := Equiv.sumCongr (MulAction.toPerm g) (MulAction.toPerm g)
  map_one' := by
    apply Equiv.ext
    rintro (x|x) <;> simp
  map_mul' := by
    intro x y
    apply Equiv.ext
    rintro (a|a) <;> simp [mul_smul]

theorem perm_left (g x : G) : perm A B g (left A B x) = left A B (g*x) := rfl
theorem perm_right (g x : G) : perm A B g (right A B x) = right A B (g*x) := rfl

theorem perm_graph (g : G) (x y) (ha : (graph A B).Adj x y) :
    (graph A B).Adj (perm A B g x) (perm A B g y) := by
  obtain ⟨z,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := ha
  · exact edge A B (g*z)
  exact (edge A B (g*z)).symm

theorem perm_oriented (g : G) (x y) (ha : (graph A B).Adj x y) :
    perm A B g x ≠ y := by
  obtain ⟨z,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := ha <;> intro he <;> cases he

variable {A B} {K H : Subgroup G} [hK : K.Normal] [hH : H.Normal]

theorem fixes (hk : K ≤ A ⊓ B) {g : G} (hg : g ∈ K) : perm A B g = 1 := by
  apply Equiv.ext
  intro v
  obtain ⟨x,hx|hx⟩ := vertex _ _ v <;> subst v
  · have h : x⁻¹*(g*x) ∈ K := by
      simpa only [inv_inv,mul_assoc] using hK.conj_mem _ hg x⁻¹
    exact congrArg Sum.inl (QuotientGroup.eq.mpr (hk h).1).symm
  have h : x⁻¹*(g*x) ∈ K := by simpa only [inv_inv,mul_assoc] using hK.conj_mem _ hg x⁻¹
  exact congrArg Sum.inr (QuotientGroup.eq.mpr (hk h).2).symm

theorem stabilizer (ha : H ⊓ A ≤ K) (hb : H ⊓ B ≤ K) {g : G} (hg : g ∈ H)
    (v) (hv : perm A B g v = v) : g ∈ K := by
  obtain ⟨x,hx⟩ := vertex _ _ v
  have h : x⁻¹*(g*x) ∈ H := by simpa only [inv_inv,mul_assoc] using hH.conj_mem _ hg x⁻¹
  have he : x⁻¹*(g*x) ∈ K := by
    rcases hx with rfl | rfl
    · exact ha ⟨h,QuotientGroup.eq.mp (Sum.inl.inj hv.symm)⟩
    exact hb ⟨h,QuotientGroup.eq.mp (Sum.inr.inj hv.symm)⟩
  simpa only [mul_inv_cancel_left,mul_inv_cancel_right] using hK.conj_mem _ he x

theorem free_quotient (hg : Generate A B) (hs : Splits A B)
    (hk : K ≤ A ⊓ B) (ha : H ⊓ A ≤ K) (hb : H ⊓ B ≤ K) :
    IsFreeGroup (H ⧸ K.subgroupOf H) := by
  let f := (perm A B).comp H.subtype
  have he : K.subgroupOf H ≤ f.ker := fun _ h => fixes hk h
  let π := QuotientGroup.lift _ f he
  let _ := MulAction.compHom (Vertex A B) π
  have hw (g : H) (v : Vertex A B) :
      (QuotientGroup.mk g : H ⧸ K.subgroupOf H) • v = perm A B g.val v :=
    congrArg (fun p : Equiv.Perm (Vertex A B) => p v) (QuotientGroup.lift_mk _ he g)
  apply Tree.free_action (G := H ⧸ K.subgroupOf H) (tree hg hs)
  · intro g x y hxy
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
    rw [hw,hw]
    exact perm_graph _ _ _ _ _ hxy
  · intro g v hv
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
    rw [hw] at hv
    exact (QuotientGroup.eq_one_iff _).mpr (stabilizer ha hb a.prop _ hv)
  · intro g x y hxy hx
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
    rw [hw] at hx
    exact (perm_oriented _ _ _ _ _ hxy hx).elim

end CosetTree
end
end FreeCenter
