module

public import FreeCenter.Hughes.Selection
public import FreeCenter.ColumnReduction
public import FreeCenter.SkewSimple

/-! Column combinations indexed by translates in `rem:L537`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


open SkewMonoidAlgebra TreeDistance
open Matrix hiding single

variable {A G : Type*} [DivisionRing A] [Group G] [MulSemiringAction G A]
  {m n : Type} [Fintype m] [Fintype n]

local notation "R" => SkewMonoidAlgebra A G

section

variable [DecidableEq G] [DecidableEq n]

def words (x : m → R) : Finset G :=
  Finset.univ.biUnion fun i => (x i).support

def terms (v : n → R) : Finset (n × G) :=
  Finset.univ.biUnion fun j => (v j).support.image (Prod.mk j)

def term (v : n → R) (p : n × G) : n → R :=
  Pi.single p.1 (single p.2 ((v p.1).coeff p.2))

omit [Group G] [MulSemiringAction G A] in
theorem mem_terms {v : n → R} {p : n × G} :
    p ∈ terms v ↔ p.2 ∈ (v p.1).support := by
  cases p
  simp [terms]

omit [Group G] [MulSemiringAction G A] in
theorem sum_terms (v : n → R) : ∑ p ∈ terms v, term v p = v := by
  unfold terms
  rw [Finset.sum_biUnion]
  · funext j
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [Finset.sum_image,Finset.sum_apply]
      · simp only [term, Pi.single_eq_same]
        exact sum_coeff_single _
      exact fun _ _ _ _ h => (Prod.mk.inj h).2
    · intro l _ hl
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun p hp => by
        obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hp
        exact Pi.single_eq_of_ne (Ne.symm hl) _
  · intro j _ k _ hj
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_,_,he⟩ := Finset.mem_image.mp hp'
    exact hj (Prod.mk.inj he).1.symm

theorem part_unit (v : n → R) (Q : Finset (n × G)) (hQ : Q ⊆ terms v)
    {p : n × G} (hp : p ∈ Q) (h : ∀ q ∈ Q, q.1 = p.1 → q = p) :
    IsUnit ((∑ q ∈ Q, term v q) p.1) := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem p hp,term,Pi.single_eq_same]
  · have hc : IsUnit ((v p.1).coeff p.2) :=
      isUnit_iff_ne_zero.mpr (mem_support_iff.mp (mem_terms.mp (hQ hp)))
    have hu := (hc.map (singleOneRingHom (G := G))).mul
      ((Group.isUnit p.2).map (SkewMonoidAlgebra.of A G))
    change IsUnit (single (1 : G) _ * single p.2 (1 : A)) at hu
    rwa [single_mul_single, one_smul, one_mul, mul_one] at hu
  · intro q hq hne
    exact Pi.single_eq_of_ne (fun he => hne (h q hq he.symm)) _

def atWord (g : G) : R →+ A := AddMonoidHom.mk' (fun x : R => x.coeff g) (fun x y => by rw [coeff_add, add_apply])

theorem part_support (M : Matrix m n R) (v : n → R) (Q : Finset (n × G)) (x : G)
    (hx : x ∈ words (M.mulVec (∑ q ∈ Q, term v q))) :
    ∃ p ∈ Q, touches (fun j => words (M.col j)) p x := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
  have hh : atWord x ((M.mulVec (∑ q ∈ Q, term v q)) i) ≠ 0 := mem_support_iff.mp hi
  rw [mulVec_sum, Finset.sum_apply, _root_.map_sum] at hh
  obtain ⟨p,hp,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  rw [term, mulVec_single] at hn
  have ha : x ∈ (M i p.1 * single p.2 ((v p.1).coeff p.2)).support :=
    mem_support_iff.mpr hn
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (support_mul_single_subset _ _ _ ha)
  exact ⟨p,hp,a,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩,he⟩

theorem overlap (M : Matrix m n R) (v : n → R) (hv : M.mulVec v = 0)
    (Q : Finset (n × G)) (hQ : Q ⊆ terms v)
    (x : G) (hx : x ∈ words (M.mulVec (∑ q ∈ Q, term v q))) :
    meets (fun j => words (M.col j)) (terms v) Q x := by
  refine ⟨part_support _ _ _ _ hx,?_⟩
  have he : M.mulVec (∑ p ∈ terms v \ Q, term v p) = - M.mulVec (∑ p ∈ Q, term v p) := by
    rw [← add_eq_zero_iff_eq_neg, ← mulVec_add,Finset.sum_sdiff hQ,sum_terms,hv]
  have hx' : x ∈ words (M.mulVec (∑ p ∈ terms v \ Q, term v p)) := by
    rw [he]
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_biUnion.mpr ⟨i,hi,?_⟩
    rw [Pi.neg_apply, mem_support_iff, coeff_neg, neg_apply]
    exact neg_ne_zero.mpr (mem_support_iff.mp h)
  obtain ⟨p,hp,ht⟩ := part_support _ _ _ _ hx'
  exact ⟨p,(Finset.mem_sdiff.mp hp).1,(Finset.mem_sdiff.mp hp).2,ht⟩

end
end Hughes
end
end FreeCenter
