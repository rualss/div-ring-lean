module

public import FreeCenter.Recovery.Setting

/-! The two instances of `aux:reduction`, `lem:subnormal` and
`aux:lifts`. For A both quadratic components can be conjugated
by arbitrary units, in particular by u. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


variable {D L : Type*} [DivisionRing D] [DivisionRing L]

def derivedProject (D : Type*) [DivisionRing D] :
    commutator Dˣ →* projectiveCommutator D :=
  ((project D).comp (commutator Dˣ).subtype).codRestrict _ (fun x => by
    rw [← map_commutator_project]
    exact ⟨x.val,x.prop,rfl⟩)

theorem derivedProject_val (x : commutator Dˣ) :
    (derivedProject D x).val = project D x.val := rfl

theorem derivedProject_surjective (D : Type*) [DivisionRing D] :
    Function.Surjective (derivedProject D) := by
  intro x
  have hx := (map_commutator_project D).ge x.prop
  obtain ⟨g,hg,he⟩ := hx
  exact ⟨⟨g,hg⟩,Subtype.ext he⟩

theorem derivedProject_one (x : commutator Dˣ) :
    derivedProject D x = 1 ↔ x.val ∈ Subgroup.center Dˣ := by
  rw [← Subtype.val_inj,derivedProject_val,Subgroup.coe_one]
  exact QuotientGroup.eq_one_iff _

open Recovery

def EC.setting (h : EC k V) (Φ : ProjectiveUnits V →* ProjectiveUnits L)
    (hi : Function.Injective Φ) (ha : AlmostSubnormal Φ.range) :
    Setting k V Vˣ L where
  inc := MonoidHom.id _
  faithful := Function.injective_id
  center := h.unit_center
  Φ := Φ.comp (project V)
  kernel x := by rw [MonoidHom.comp_apply,map_eq_one_iff _ hi]; exact h.project_eq_one x
  divisible := h.divisible_generators
  almost := by rwa [MonoidHom.range_comp,(MonoidHom.range_eq_top.mpr (project_central V).onto),
    Subgroup.map_top]

def EC.component (h : EC k V) {t : Vˣ} (ht : TransUnit k t) :
    Component k V (MonoidHom.id Vˣ) := ⟨AlgHom.id _ _,MonoidHom.id _,fun _ => rfl,h,⟨_,ht⟩⟩

namespace Model

variable {C : Type*} [DivisionRing C] [Algebra k C] (M : Model.{u} k C)

theorem divisible : GeneratedByDivisibleElements M.N := by
  let j := Classical.arbitrary M.ι
  obtain ⟨a,ha⟩ := M.internal j
  have hy (n : ℕ) (hn : 0 < n) : ∃ y : M.N, y^n = M.Y := by
    obtain ⟨y,he⟩ := M.L.rich.ecA.unit_root M.root.y hn
    exact ⟨M.aUnits y,by rw [← map_pow,he]; rfl⟩
  apply top_unique
  rw [← (M.pair j).spans,Subgroup.closure_le,Set.insert_subset_iff,Set.singleton_subset_iff]
  refine ⟨Subgroup.subset_closure hy,Subgroup.subset_closure ?_⟩
  intro n hn
  obtain ⟨y,he⟩ := hy n hn
  exact ⟨MulAut.conj a y,by rw [← map_pow,he,ha]⟩

theorem unit_center : Subgroup.center M.Dˣ = Scalars k M.D :=
  (unitsOf_ringCenter M.D).symm.trans (congrArg unitsOf M.main.central)

def setting (Φ : projectiveCommutator M.D →* ProjectiveUnits L)
    (hi : Function.Injective Φ) (ha : AlmostSubnormal Φ.range) :
    Setting k M.D M.N L where
  inc := M.N.subtype
  faithful := M.N.subtype_injective
  center := M.unit_center
  Φ := Φ.comp (derivedProject M.D)
  kernel x := by
    rw [MonoidHom.comp_apply,map_eq_one_iff _ hi,derivedProject_one,M.unit_center]
    rfl
  divisible := M.divisible
  almost := by rwa [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr (derivedProject_surjective _),
    Subgroup.map_top]

def componentE : Component k M.E M.N.subtype :=
  ⟨M.fields.inE,M.eUnits,fun _ => rfl,M.L.rich.ecE,⟨M.L.c,M.L.c_trans⟩⟩

def componentA : Component k M.A M.N.subtype :=
  ⟨M.fields.inA,M.aUnits,fun _ => rfl,M.L.rich.ecA,⟨M.root.y,M.root.trans_y⟩⟩

def componentB : Component k M.B M.N.subtype :=
  ⟨M.fields.inB,M.bUnits,fun _ => rfl,M.L.rich.ecB,
    ⟨umap M.fields.g M.L.c,(transcendental_map_iff M.fields.g).mpr M.L.c_trans⟩⟩

def moved (P : Component k V M.N.subtype) (z : M.Dˣ) : Component k V M.N.subtype where
  i := (innerAlg k z).comp P.i
  j := (M.twist z).comp P.j
  units x := by
    change (M.twist z (P.j x)).val = _
    rw [M.twist_val,show (P.j x).val = _ from P.units x]
    exact Units.ext rfl
  ec := P.ec
  trans := P.trans

end Model

end
end FreeCenter
