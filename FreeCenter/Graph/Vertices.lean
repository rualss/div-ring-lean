module

public import FreeCenter.Graph.Normal

/-! Vertices, conjugacies and common centralizers of nonedges
in `thm:graph`, lines 1206–1220. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Graph


namespace Data

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] {S : Set ℕ}
    {M : Model.{u} k C} (d : Data S M)

def first (i : Side) := M.aUnits (MulAut.conj (umap M.fields.f (d.p i)) M.root.y)
def second (j : Side) := M.uA (MulAut.conj (umap M.fields.f (d.q j)) M.root.y)

def vertex : Vertex → M.N := Sum.elim d.first d.second

theorem a_conj (x : M.Eˣ) :
    M.aUnits (MulAut.conj (umap M.fields.f x) M.root.y) = MulAut.conj (M.eUnits x) M.Y := by
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv]
  rfl

theorem first_eq (i) : d.first i = MulAut.conj (M.eUnits (d.p i)) M.Y :=
  a_conj _

theorem second_eq (j) :
    (d.second j : M.Dˣ) = MulAut.conj (M.fields.u*M.fields.inU (d.q j)) M.root.Y := by
  change (M.twist M.fields.u (M.aUnits _) : M.Dˣ) = _
  rw [M.twist_val,a_conj,map_mul,MulAut.mul_apply]
  rfl

theorem u_comm (x : M.Eˣ) (h : M.L.σ x = x) : Commute M.fields.u (M.fields.inU x) :=
  Units.ext (M.fields.u_coeff h).eq

theorem edge_conj {i j} (h : edge S i j) :
    ∃ a : M.ι, MulAut.conj (M.eUnits (d.p i)) (M.Z a) = d.second j := by
  obtain ⟨a,ha⟩ := d.edgeWord _ _ h
  refine ⟨a,Subtype.ext ?_⟩
  change MulAut.conj (M.fields.inU (d.p i)) (MulAut.conj
    (M.fields.u * M.fields.inU (M.L.r a)) M.root.Y) = _
  rw [d.second_eq,← MulAut.mul_apply,← map_mul,ha,map_mul M.fields.inU,
    map_inv,← mul_assoc,← (u_comm _ (d.fixedP i)).eq,mul_assoc,mul_inv_cancel_left]

theorem edge_result {i j} (h : edge S i j) :
    PositivePair (d.first i) (d.second j) ∧ WordRelation (d.first i) (d.second j) := by
  obtain ⟨a,ha⟩ := d.edge_conj h
  rw [d.first_eq,← ha]
  exact ⟨(M.pair a).image (MulAut.conj _).toMonoidHom (MulAut.conj _).surjective,
    (M.pair_word a).map (MulAut.conj _).toMonoidHom⟩

theorem all_conjugate (x : Vertex) : ∃ a : M.N, MulAut.conj a M.Y = d.vertex x := by
  rcases x with i | j
  · exact ⟨_,(d.first_eq i).symm⟩
  obtain ⟨i,_,hi⟩ := extension S {j} (Set.finite_singleton _) {j} Set.Subset.rfl 0
  obtain ⟨a,ha⟩ := d.edge_conj ((hi j rfl).2.mpr rfl)
  obtain ⟨b,hb⟩ := M.internal a
  exact ⟨M.eUnits (d.p i)*b,by rw [map_mul,MulAut.mul_apply,hb,ha]; rfl⟩

theorem across {i j} (h : ¬edge S i j) :
    ∃ a : M.N, NormalGenerator a ∧ Commute a (d.first i) ∧ Commute a (d.second j) := by
  obtain ⟨g,hg,hf,hi,hj,hy⟩ := d.nonedge i j h
  have he : Commute (M.eUnits g) M.Y := hy.symm.map M.aUnits
  have h₁ : Commute (M.eUnits g) (d.first i) := by
    rw [d.first_eq,MulAut.conj_apply]
    have hu := hi.map M.eUnits
    exact (hu.mul_right he).mul_right hu.inv_right
  have h₂ : Commute (M.eUnits g) (d.second j) := by
    apply Subtype.ext
    have hu := (u_comm g hf).symm.mul_right (hj.map M.fields.inU)
    have h₀ : Commute (M.fields.inU g) M.root.Y := hy.symm.map M.fields.Aunits
    change M.fields.inU g * (d.second j : M.Dˣ) = (d.second j : M.Dˣ) * M.fields.inU g
    rw [d.second_eq,MulAut.conj_apply]
    exact ((hu.mul_right h₀).mul_right hu.inv_right).eq
  exact ⟨_,M.normal_E g hg,h₁,h₂⟩

theorem same {f : M.Aˣ →* M.N}
    (h : ∀ a : M.Aˣ, (a : M.A) ∉ (algebraMap k M.A).fieldRange → NormalGenerator (f a))
    (x y : M.Aˣ) :
    ∃ a : M.N, NormalGenerator a ∧ Commute a (f x) ∧ Commute a (f y) := by
  obtain ⟨a,ha,hc⟩ := M.L.rich.ecA.common {(x : M.A),(y : M.A)}
    ((Set.finite_singleton _).insert _)
  have he (z : M.Aˣ) (hz : (z : M.A) ∈ ({(x : M.A),(y : M.A)} : Set M.A)) :
      Commute a z := Units.ext (mem_centralizer.mp hc _ hz).symm
  exact ⟨_,h a ha,(he x (by simp)).map f,(he y (by simp)).map f⟩

theorem nonedge_witness {x y : Vertex} (h : ¬ Adj S x y) :
    ∃ a : M.N, NormalGenerator a ∧ Commute a (d.vertex x) ∧ Commute a (d.vertex y) := by
  rcases x with x | x <;> rcases y with y | y
  · exact same M.normal_A _ _
  · exact d.across h
  · obtain ⟨a,ha,hx,hy⟩ := d.across (i := y) (j := x) h
    exact ⟨a,ha,hy,hx⟩
  · exact same M.normal_uA _ _

end Data
end Graph
end
end FreeCenter
