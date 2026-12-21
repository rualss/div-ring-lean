module

public import FreeCenter.Density.Transvections

/-! Four conjugates with prescribed signs, their equivariance and
their continuous dependence on the conjugators. See `lem:four` and
the approximation in `thm:dense`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {G : Type*} [Group G]


/-- A conjugate and an inverse conjugate. -/
def two (g p q : G) := MulAut.conj p g * MulAut.conj q g⁻¹

def four (g p q r s : G) := two g p q * two g r s

def ByFour (H : Subgroup G) (g x : G) : Prop :=
  ∃ p q r s : H, x = four g p q r s

variable {H : Subgroup G} {g x : G}

theorem map_two {L : Type*} [Group L] (f : G →* L) (g p q : G) :
    f (two g p q) = two (f g) (f p) (f q) := by
  simp only [two,MulAut.conj_apply,map_mul,map_inv]

theorem map_four {L : Type*} [Group L] (f : G →* L) (g p q r s : G) :
    f (four g p q r s) = four (f g) (f p) (f q) (f r) (f s) := by
  rw [four,map_mul,map_two,map_two,four]

theorem ByFour.conj (h : ByFour H g x) (u : G) (hu : u ∈ H) :
    ByFour H g (MulAut.conj u x) := by
  obtain ⟨p,q,r,s,rfl⟩ := h
  refine ⟨⟨u,hu⟩*p,⟨u,hu⟩*q,⟨u,hu⟩*r,⟨u,hu⟩*s,?_⟩
  simp only [four,two,Subgroup.coe_mul,map_mul,MulAut.mul_apply]

theorem ByFour.change [hn : H.Normal] (h : ByFour H g x) (u : G) :
    ByFour H (MulAut.conj u g) (MulAut.conj u x) := by
  let c (a : H) : H := ⟨MulAut.conj u a.val,hn.conj_mem _ a.prop _⟩
  obtain ⟨p,q,r,s,rfl⟩ := h
  exact ⟨c p,c q,c r,c s,map_four (MulAut.conj u).toMonoidHom _ _ _ _ _⟩

theorem ByFour.of_change [H.Normal] (u : G)
    (h : ByFour H (MulAut.conj u g) (MulAut.conj u x)) : ByFour H g x := by
  simpa only [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply] using h.change u⁻¹

theorem ByFour.double (g : G) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    ByFour H g ⁅⁅g,a⁆,b⁆ := by
  refine ⟨1,⟨a,ha⟩,⟨b*a,mul_mem hb ha⟩,⟨b,hb⟩,?_⟩
  simp only [commutatorElement_def,four,two,MulAut.conj_apply,Subgroup.coe_one,one_mul,
    inv_one,mul_one,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]

theorem ByFour.one (H : Subgroup G) (g : G) : ByFour H g 1 :=
  ⟨1,1,1,1,by simp [four,two]⟩

theorem two_mem {K : Subgroup G} [h : K.Normal] (hg : g ∈ K) (p q : G) : two g p q ∈ K :=
  mul_mem (h.conj_mem _ hg p) (h.conj_mem _ (inv_mem hg) q)

theorem four_mem {K : Subgroup G} [K.Normal] (hg : g ∈ K) (p q r s : G) :
    four g p q r s ∈ K :=
  mul_mem (two_mem hg _ _) (two_mem hg _ _)

section

variable [TopologicalSpace G] [IsTopologicalGroup G] {L : Type*} [Group L]

/-- Every neighborhood of a four-term product contains a product with
the same signs and conjugators from any specified dense image. -/
theorem ByFour.approximate (h : ByFour H g x) (f : L →* H) (hf : DenseRange f)
    {U : Set G} (hu : IsOpen U) (hx : x ∈ U) :
    ∃ p q r s : L, four g (f p) (f q) (f r) (f s) ∈ U := by
  obtain ⟨p,q,r,s,rfl⟩ := h
  let F (z : H × H × H × H) := four g z.1 z.2.1 z.2.2.1 z.2.2.2
  have hc : Continuous F := by
    unfold F four two
    simp only [MulAut.conj_apply]
    fun_prop
  obtain ⟨⟨i,j,k,l⟩,hm⟩ := (hf.prodMap (hf.prodMap (hf.prodMap hf))).exists_mem_open
    (hu.preimage hc) ⟨(p,q,r,s),hx⟩
  exact ⟨i,j,k,l,hm⟩

end
end
end FreeCenter
