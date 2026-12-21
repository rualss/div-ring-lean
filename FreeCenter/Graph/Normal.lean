module

public import FreeCenter.Graph.Setup

/-! Common centralizers and normal generation in `aux:normal`
and `thm:graph`(a). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section


section Group

variable {G H : Type*} [Group G] [Group H]

/-- Every normal subgroup containing x contains the whole group. -/
def NormalGenerator (x : G) : Prop := ∀ K : Subgroup G, K.Normal → x ∈ K → K = ⊤

theorem NormalGenerator.noncentral {x : G} (h : NormalGenerator x)
    [Group.IsPerfect G] [Nontrivial H] (f : G →* H) (hf : Function.Surjective f) :
    f x ∉ Subgroup.center H := by
  intro he
  have hc := h ((Subgroup.center H).comap f) inferInstance he
  have htop : Subgroup.center H = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨b,rfl⟩ := hf a
    exact (show b ∈ (Subgroup.center H).comap f from hc.symm ▸ Subgroup.mem_top b)
  have he' : commutator G ≤ f.ker := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    apply MonoidHom.mem_ker.mpr
    rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]
    have hm : f a ∈ Subgroup.center H := htop.symm ▸ Subgroup.mem_top _
    rw [← Subgroup.mem_center_iff.mp hm (f b),mul_assoc (f b),mul_inv_cancel,mul_one,mul_inv_cancel]
  rw [Group.IsPerfect.commutator_eq_top] at he'
  obtain ⟨a,ha⟩ := exists_ne (1 : H)
  obtain ⟨b,rfl⟩ := hf a
  exact ha (he' (Subgroup.mem_top _))

def PositivePair (x y : G) := Subsemigroup.closure ({x,y} : Set G) = ⊤

theorem PositivePair.spans {x y : G} (h : PositivePair x y) :
    Subgroup.closure ({x,y} : Set G) = ⊤ := by
  apply top_unique
  intro a _
  have hx : a ∈ Subsemigroup.closure ({x,y} : Set G) := h.symm ▸ Subsemigroup.mem_top _
  exact (Subsemigroup.closure_le (s := ({x,y} : Set G))
    (S := (Subgroup.closure ({x,y} : Set G)).toSubmonoid.toSubsemigroup)).mpr
      Subgroup.subset_closure hx

theorem PositivePair.symm {x y : G} (h : PositivePair x y) : PositivePair y x := by
  rwa [PositivePair,Set.pair_comm]

theorem PositivePair.image {x y : G} (h : PositivePair x y)
    (f : G →* H) (hf : Function.Surjective f) : PositivePair (f x) (f y) := by
  let S := Subsemigroup.closure ({f x,f y} : Set H)
  have hsub : Subsemigroup.closure ({x,y} : Set G) ≤ S.comap f := by
    apply Subsemigroup.closure_le.mpr
    rintro a (rfl | ha)
    · exact (show f a ∈ S from Subsemigroup.subset_closure (by simp))
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact (show f a ∈ S from Subsemigroup.subset_closure (by simp))
  apply top_unique
  intro a _
  obtain ⟨b,rfl⟩ := hf a
  exact hsub (show b ∈ Subsemigroup.closure ({x,y} : Set G) from Eq.symm h ▸ Subsemigroup.mem_top _)

theorem Generates.centralizer {x y : G} (h : Subgroup.closure ({x,y} : Set G) = ⊤) :
    Subgroup.centralizer ({x,y} : Set G) = Subgroup.center G := by
  rw [← Subgroup.centralizer_closure, h, Subgroup.coe_top, Subgroup.centralizer_univ]

end Group

open Term

theorem EC.common {k V : Type*} [Field k] [DivisionRing V] [Algebra k V] (h : EC k V)
    (X : Set V) (hx : X.Finite) :
    ∃ a : Vˣ, (a : V) ∉ (algebraMap k V).fieldRange ∧ (a : V) ∈ centralizer X := by
  obtain ⟨L,_,_,i,u,_,_,hi,_,hc,_⟩ := Skew.adjoin_central (AlgEquiv.refl : V ≃ₐ[k] V)
  have ht := IndependentPowers.transcendental (i := i) hi
  obtain ⟨W,_,_,j,w,_,hw⟩ := separates_in_extension (algebraMap k L).fieldRange
    (fun a => (algebraMap k L).mem_fieldRange_self _) (transcendental_not_scalar ht)
  let eq (x : V) : Term V Bool × Term V Bool := (param x * var false,var false * param x)
  let S : System V Bool :=
    ⟨eq '' X,{(var false * var true,var true * var false)},hx.image _,Set.finite_singleton _⟩
  let a := fun b : Bool => if b then w else j u
  have hs : S.Solved (j.comp i).toRingHom a := by
    constructor
    · rintro _ ⟨x,_,rfl⟩
      change j (i x) * j u = j u * j (i x)
      rw [← map_mul,← map_mul,hc]
    · rintro _ rfl; exact hw
  obtain ⟨y,hy,hy'⟩ := h.transfer _ (centralOver_algHom (j.comp i)) S a hs
  have hn : y false * y true ≠ y true * y false := hy' _ rfl
  have he : y false ∉ (algebraMap k V).fieldRange := by
    rintro ⟨a,ha⟩
    exact hn (ha ▸ Algebra.commutes a (y true))
  exact ⟨Units.mk0 _ (show y false ≠ 0 from fun e => he (e ▸ zero_mem _)),he,
    mem_centralizer.mpr fun x h => hy _ ⟨x,h,rfl⟩⟩


theorem positive_inside {G : Type*} [Group G] {N : Subgroup G} {x y : N}
    (h : Subsemigroup.closure ({(x : G),(y : G)} : Set G) = N.toSubmonoid.toSubsemigroup) :
    PositivePair x y := by
  apply top_unique
  intro a _
  have he : N.subtype a ∈ Subsemigroup.closure (N.subtype '' ({x,y} : Set N)) := by
    rw [Set.image_pair]
    change (a : G) ∈ Subsemigroup.closure ({(x : G),(y : G)} : Set G)
    rw [h]; exact a.prop
  obtain ⟨b,hb,hb'⟩ := lift_positive N.subtype he
  exact N.subtype_injective hb' ▸ hb

theorem EC.normal_units {k V G : Type*} [Field k] [DivisionRing V] [Algebra k V] [Group G]
    (h : EC k V) (f : Vˣ →* G) {H : Subgroup G} (hn : H.Normal) {x : Vˣ}
    (hx : (x : V) ∉ (algebraMap k V).fieldRange) (he : f x ∈ H) (a : Vˣ) : f a ∈ H := by
  have hc (p z) (hz : f z ∈ H) : f (MulAut.conj p z) ∈ H := by
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv]
    exact hn.conj_mem _ hz _
  obtain ⟨p,q,r,s,ha⟩ := h.four_units hx a
  rw [ha,map_mul,map_mul,map_mul]
  have hi : f x⁻¹ ∈ H := by rw [map_inv]; exact inv_mem he
  exact mul_mem (mul_mem (hc p _ he) (hc q _ hi)) (mul_mem (hc r _ he) (hc s _ hi))

namespace Model

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] (M : Model.{u} k C)

abbrev N := M.fields.N
abbrev A := M.fields.A
abbrev B := M.fields.B

def aUnits : M.Aˣ →* M.N := M.fields.Aunits.codRestrict M.N (M.fields.contains_A M.L.rich)
def bUnits : M.Bˣ →* M.N := M.fields.Bunits.codRestrict M.N (M.fields.contains_B M.L.rich)
def eUnits : M.Eˣ →* M.N := M.fields.inU.codRestrict M.N (M.fields.contains_E M.L.rich)

def twist (d : M.Dˣ) : M.N →* M.N :=
  ((MulAut.conj d).toMonoidHom.comp M.N.subtype).codRestrict M.N
    (fun a => Subgroup.Normal.conj_mem _ a.prop d)

def uA := (M.twist M.fields.u).comp M.aUnits

theorem twist_val (d : M.Dˣ) (a : M.N) :
    (M.twist d a : M.Dˣ) = MulAut.conj d (a : M.Dˣ) := rfl
theorem twist_onto (d : M.Dˣ) : Function.Surjective (M.twist d) := by
  intro x
  exact ⟨M.twist d⁻¹ x,Subtype.ext (by
    rw [twist_val,twist_val,← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply])⟩

def Y := M.aUnits M.root.y
def Z (j : M.ι) : M.N := ⟨M.root.Z j,(M.root.in_N _).2⟩

theorem pair (j : M.ι) : PositivePair M.Y (M.Z j) := positive_inside (M.root.positive j)
theorem pair_word (j : M.ι) : WordRelation M.Y (M.Z j) :=
  M.N.subtype_injective (by
    simp only [map_mul,map_pow,map_one]
    exact (M.root.word_relation j).1)

theorem internal (j : M.ι) : ∃ n : M.N, MulAut.conj n M.Y = M.Z j := by
  obtain ⟨n,hn,he⟩ := M.root.internal j
  exact ⟨⟨n,hn⟩,Subtype.ext he⟩

theorem perfect : Group.IsPerfect M.N := M.fields.perfect_N M.L.rich

theorem normally_Y : NormalGenerator M.Y := by
  intro H h he
  let j := Classical.arbitrary M.ι
  obtain ⟨a,ha⟩ := M.internal j
  apply top_unique
  rw [← (M.pair j).spans,Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff,← ha]
  exact ⟨he,h.conj_mem _ he _⟩

theorem normally_r (j : M.ι) : NormalGenerator (M.eUnits (M.L.r j)) := by
  intro H h he
  obtain ⟨a,ha⟩ := M.root.conjugate_to (M.L.r j) (M.root.word j)
  have he' : MulAut.conj (M.aUnits a) M.Y = M.eUnits (M.L.r j) := Subtype.ext ha
  have hh : MulAut.conj (M.aUnits a)⁻¹ (M.eUnits (M.L.r j)) ∈ H := h.conj_mem _ he _
  rw [← he',← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply] at hh
  exact M.normally_Y H h hh

theorem normal_A (x : M.Aˣ) (hx : (x : M.A) ∉ (algebraMap k M.A).fieldRange) :
    NormalGenerator (M.aUnits x) := by
  intro H h he
  let j := Classical.arbitrary M.ι
  exact M.normally_r j H h (M.L.rich.ecA.normal_units M.aUnits h hx he
    (umap M.fields.f (M.L.r j)))

theorem normal_B (x : M.Bˣ) (hx : (x : M.B) ∉ (algebraMap k M.B).fieldRange) :
    NormalGenerator (M.bUnits x) := by
  intro H h he
  let j := Classical.arbitrary M.ι
  have hh := M.L.rich.ecB.normal_units M.bUnits h hx he (umap M.fields.g (M.L.r j))
  exact M.normally_r j H h ((show M.bUnits (umap M.fields.g (M.L.r j)) =
    M.eUnits (M.L.r j) from Subtype.ext (M.fields.Bunits_even _)) ▸ hh)

theorem normal_E (x : M.Eˣ) (hx : (x : M.E) ∉ (algebraMap k M.E).fieldRange) :
    NormalGenerator (M.eUnits x) := M.normal_A (umap M.fields.f x) (nonscalar_map M.fields.f hx)

theorem normal_uA (x : M.Aˣ) (hx : (x : M.A) ∉ (algebraMap k M.A).fieldRange) :
    NormalGenerator (M.uA x) := by
  intro H h he
  let j := Classical.arbitrary M.ι
  have hh := M.L.rich.ecA.normal_units M.uA h hx he (umap M.fields.f (M.L.r j))
  have hs : M.uA (umap M.fields.f (M.L.r j)) = M.eUnits (M.L.r j) :=
    Subtype.ext (M.root.identities j).1.mul_inv_cancel
  exact M.normally_r j H h (hs ▸ hh)

end Model

end
end FreeCenter
