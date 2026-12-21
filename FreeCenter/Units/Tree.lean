module

public import FreeCenter.Units.Periodic
public import FreeCenter.Tree.Action

/-! The tree of the actual unit amalgam and the intersection with M,
`base:free-tree` and `thm:units`(c). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open CosetTree

theorem unit_generate : Generate T.j₀.range T.j₁.range :=
  fun K ha hb => T.generates_units K (fun a => ha ⟨a,rfl⟩) (fun b => hb ⟨b,rfl⟩)

theorem unit_splits : Splits T.j₀.range T.j₁.range := by
  intro f g h
  let L : ∀ i, T.factorGroup i →* Equiv.Perm (T.Rˣ × Bool)
    | false => f.comp T.j₀
    | true => g.comp T.j₁
  have he : ∀ i, (L i).comp (T.toFactor i) = f.comp T.j := by
    rintro (_|_)
    · rfl
    ext1 x
    change g (T.j₁ (umap T.g x)) = f (T.j x)
    rw [j_right]
    exact (h _ ⟨⟨_,T.j_left x⟩,⟨_,T.j_right x⟩⟩).symm
  let m := (Monoid.PushoutI.lift L (f.comp T.j) he).comp T.unitAmalgam.symm.toMonoidHom
  have hf (i) (x : T.factorGroup i) : m (T.fromFactor i x) = L i x := by
    rw [← T.unitAmalgam_of]
    change Monoid.PushoutI.lift L _ he (T.unitAmalgam.symm (T.unitAmalgam _)) = _
    rw [MulEquiv.symm_apply_apply,Monoid.PushoutI.lift_of]
  refine ⟨m,?_,?_⟩
  · rintro _ ⟨x,rfl⟩; exact hf false x
  · rintro _ ⟨x,rfl⟩; exact hf true x

theorem unit_tree : (graph T.j₀.range T.j₁.range).IsTree := tree T.unit_generate T.unit_splits

end Twins

namespace Model

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] (M : Model.{u} k C)

theorem scalar_factors :
    M.scalarN.comap M.ringN ≤ M.fields.j₀.range ⊓ M.fields.j₁.range := by
  intro x hx
  obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp
    (show (M.fields.inR x : M.D) ∈ (algebraMap k M.D).fieldRange from hx)
  have hn : algebraMap k M.E a ≠ 0 := by
    intro he
    exact (M.fields.inR x).ne_zero (ha.symm.trans ((M.fields.inE.commutes a).symm.trans
      (by change M.fields.inE (algebraMap k M.E a) = _; rw [he,map_zero])))
  let c := Units.mk0 _ hn
  have he : M.fields.j c = x := M.fields.inNR_injective M.L.rich
    (Subtype.ext (Units.ext ((M.fields.inE.commutes a).trans ha)))
  exact ⟨⟨_,(M.fields.j_left c).trans he⟩,⟨_,(M.fields.j_right c).trans he⟩⟩

theorem stabilizers (A : Subgroup M.N) [A.Normal] (ha : A ≠ ⊤) :
    A.comap M.ringN ⊓ M.fields.j₀.range ≤ M.scalarN.comap M.ringN ∧
    A.comap M.ringN ⊓ M.fields.j₁.range ≤ M.scalarN.comap M.ringN := by
  constructor
  · rintro _ ⟨hx,⟨x,rfl⟩⟩
    have hc : (x : M.A) ∈ (algebraMap k M.A).fieldRange :=
      Classical.byContradiction fun hn => ha (M.normal_A x hn A inferInstance hx)
    obtain ⟨a,h⟩ := RingHom.mem_fieldRange.mp hc
    exact RingHom.mem_fieldRange.mpr ⟨a,(M.fields.inA.commutes a).symm.trans (congrArg _ h)⟩
  · rintro _ ⟨hx,⟨x,rfl⟩⟩
    have hc : (x : M.B) ∈ (algebraMap k M.B).fieldRange :=
      Classical.byContradiction fun hn => ha (M.normal_B x hn A inferInstance hx)
    obtain ⟨a,h⟩ := RingHom.mem_fieldRange.mp hc
    exact RingHom.mem_fieldRange.mpr ⟨a,(M.fields.inB.commutes a).symm.trans (congrArg _ h)⟩

theorem meet_free (A : Subgroup M.N) [A.Normal] (ha : A ≠ ⊤) :
    IsFreeGroup (M.projectiveMeet A) := by
  let H := A.comap M.ringN
  let K := M.scalarN.comap M.ringN
  obtain ⟨hl,hr⟩ := M.stabilizers A ha
  have := CosetTree.free_quotient M.fields.unit_generate M.fields.unit_splits M.scalar_factors hl hr
  let f : H →* M.meet A := (M.ringN.comp H.subtype).codRestrict _
    (fun x => ⟨x.prop,⟨x.val,rfl⟩⟩)
  have hf : Function.Surjective f := by
    rintro ⟨x,hx,⟨u,rfl⟩⟩
    exact ⟨⟨u,hx⟩,rfl⟩
  let π := (QuotientGroup.mk' (M.scalarN.subgroupOf (M.meet A))).comp f
  have hp : Function.Surjective π := (QuotientGroup.mk'_surjective _).comp hf
  have hk : π.ker = K.subgroupOf H := by
    ext1 x
    exact QuotientGroup.eq_one_iff (f x)
  let e := (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hp)
  exact IsFreeGroup.ofMulEquiv e

end Model
end
end FreeCenter
