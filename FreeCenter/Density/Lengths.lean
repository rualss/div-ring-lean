module

public import FreeCenter.Density.Separate

/-! Explicit bounds on products of conjugates, for `thm:dense`
and `thm:units`. All conjugators in a bound belong to the same group
as the two arguments. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {G : Type*} [Group G]


def ConjugateLength (g : G) (n : ℕ) (x : G) : Prop :=
  ∃ l : List G, l.length ≤ n ∧ l.prod = x ∧
    ∀ a ∈ l, ∃ u : G, a = MulAut.conj u g ∨ a = MulAut.conj u g⁻¹

namespace ConjugateLength

variable {g x y : G} {n m : ℕ}

theorem mem (hx : ConjugateLength g n x) {K : Subgroup G} [h : K.Normal] (hg : g ∈ K) :
    x ∈ K := by
  obtain ⟨l,_,rfl,hl⟩ := hx
  apply K.list_prod_mem
  intro a ha
  obtain ⟨u,rfl|rfl⟩ := hl a ha
  · exact h.conj_mem _ hg _
  exact h.conj_mem _ (K.inv_mem hg) _

theorem mono (hx : ConjugateLength g m x) (h : m ≤ n) : ConjugateLength g n x := by
  obtain ⟨l,hl,rfl,ha⟩ := hx
  exact ⟨l,hl.trans h,rfl,ha⟩

theorem mul (hx : ConjugateLength g m x) (hy : ConjugateLength g n y) :
    ConjugateLength g (m+n) (x*y) := by
  obtain ⟨l,hl,rfl,ha⟩ := hx
  obtain ⟨r,hr,rfl,hb⟩ := hy
  exact ⟨l++r,by rw [List.length_append]; omega,List.prod_append,
    fun a h => (List.mem_append.mp h).elim (ha _) (hb _)⟩

theorem single (g p : G) : ConjugateLength g 1 (MulAut.conj p g) :=
  ⟨[_],le_rfl,mul_one _,by simpa only [List.mem_singleton,forall_eq] using
    (show ∃ u : G, MulAut.conj p g = MulAut.conj u g ∨
      MulAut.conj p g = MulAut.conj u g⁻¹ from ⟨p,Or.inl rfl⟩)⟩

theorem single_inv (g p : G) : ConjugateLength g 1 (MulAut.conj p g⁻¹) :=
  ⟨[_],le_rfl,mul_one _,by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨p,Or.inr rfl⟩⟩

theorem self (g : G) : ConjugateLength g 1 g := by simpa using single g 1

theorem one (g : G) (n : ℕ) : ConjugateLength g n 1 :=
  ⟨[],Nat.zero_le _,rfl,by simp⟩

theorem pair (g p q : G) : ConjugateLength g 2 (two g p q) :=
  (single g p).mul (single_inv g q)

theorem quad (g p q r s : G) : ConjugateLength g 4 (four g p q r s) :=
  (pair g p q).mul (pair g r s)

theorem comm_left (g p a : G) : ConjugateLength g 2 ⁅MulAut.conj p g,a⁆ := by
  have he : ⁅MulAut.conj p g,a⁆ = two g p (a*p) := by
    rw [two,map_mul,MulAut.mul_apply,map_inv,commutatorElement_def]
    simp only [MulAut.conj_apply,mul_assoc]
  rw [he]
  exact pair ..

theorem comm_right (g p a : G) : ConjugateLength g 2 ⁅a,MulAut.conj p g⁆ := by
  have he : ⁅a,MulAut.conj p g⁆ = two g (a*p) p := by
    rw [two,map_mul,MulAut.mul_apply,map_inv,commutatorElement_def]
    rfl
  rw [he]
  exact pair ..

theorem conj (hx : ConjugateLength g n x) (a : G) :
    ConjugateLength g n (MulAut.conj a x) := by
  obtain ⟨l,hl,rfl,ha⟩ := hx
  refine ⟨l.map (MulAut.conj a),by rwa [List.length_map],(map_list_prod _ _).symm,?_⟩
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  obtain ⟨b,hb⟩ := ha _ hu
  refine ⟨a*b,?_⟩
  rw [map_mul,MulAut.mul_apply,MulAut.mul_apply]
  exact hb.imp (congrArg _) (congrArg _)

/-- The same m has short expressions on both sides of conjugation
by z, although z need not lie in N. -/
theorem twice {N : Subgroup G} [N.Normal] (g p q : N) (z : G) :
    let m := ⁅MulAut.conj p g,MulAut.conj q (restrictConj N z⁻¹ g)⁆
    ConjugateLength g 2 m ∧ ConjugateLength g 2 (restrictConj N z m) := by
  refine ⟨comm_left ..,?_⟩
  rw [map_commutatorElement,show ∀ x : N, restrictConj N z (MulAut.conj q x) =
    MulAut.conj (restrictConj N z q) (restrictConj N z x) from fun x => by
      simp only [MulAut.conj_apply,map_mul,map_inv],restrictConj_cancel]
  exact comm_right ..

end ConjugateLength
end
end FreeCenter
