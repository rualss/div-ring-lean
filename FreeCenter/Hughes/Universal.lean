module

public import FreeCenter.Hughes.Test
public import FreeCenter.Hughes.Border
public import FreeCenter.Hughes.Inheritance
public import FreeCenter.Hughes.Fractions

/-! The series division closure is universal, Hughes free, and
stable under restriction to any invariant coefficient division
subring. This proves the input used from Lück–Linnell in `rem:L537`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


open SkewGroup

variable {G A D : Type*} [Group G] [DivisionRing A] [DivisionRing D]
    [MulSemiringAction G A]
local notation "R" => SkewMonoidAlgebra A G

variable [IsFreeGroup G]

/-- Every full matrix can be tested in the fraction division ring
constructed by column reduction. The edge projection transfers
the resulting pencil test to the ordered series. -/
theorem MN.inverts [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G] :
    InvertsFull (MN.inc A G) := by
  classical
  intro n _ _ X hx
  obtain ⟨D,_,i,hi⟩ := fractions A G
  let b := IsFreeGroup.basis G
  obtain ⟨m,_,_,P,hp,he,hg⟩ := Realization.border b X D _ i (MN.inc A G)
  exact hg.mp (MN.test b P hp i (he.mpr (hi.inverts _ _ hx)))

omit [IsFreeGroup G] in
/-- Give any full-matrix embedding its generated codomain. -/
theorem in_closure {f : R →+* D} (h : InvertsFull f) :
    FullFraction (f.codRestrict (Subfield.closure (Set.range f))
      (fun a => Subfield.subset_closure ⟨a,rfl⟩)) := by
  let K := Subfield.closure (Set.range f)
  let j := f.codRestrict K (fun a => Subfield.subset_closure ⟨a,rfl⟩)
  have he : K.subtype.comp j = f := rfl
  have hi : InvertsFull j := (invertsFull_comp_iff K.subtype).mp (he.symm ▸ h)
  refine ⟨hi.injective,?_,hi⟩
  apply Subfield.map_injective K.subtype
  rw [RingHom.map_field_closure,← Set.range_comp,Subfield.map_top,Subfield.fieldRange_subtype]
  rfl

theorem universal_hughes {f : R →+* D} (h : FullFraction f) : HughesFree f := by
  obtain ⟨_,_,_⟩ := Magnus.biorder G
  obtain ⟨j,hj⟩ := (h.exists_extension_iff (MN.inc A G)).mpr MN.inverts
  apply HughesFree.reflect j
  rw [hj]
  exact MN.hughes

variable {B : Type*} [DivisionRing B] [MulSemiringAction G B]

/-- For an arbitrary invariant embedding, ordered series inclusion
identifies the restricted division closure as universal. -/
theorem restriction {f : SkewMonoidAlgebra B G →+* D} (h : FullFraction f)
    (i : A →+* B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a) :
    InvertsFull (f.comp (extendMap i hi)) ∧ HughesFree (f.comp (extendMap i hi)) := by
  refine ⟨?_,(universal_hughes h).restrict i hi⟩
  obtain ⟨_,_,_⟩ := Magnus.biorder G
  obtain ⟨j,hj⟩ := (h.exists_extension_iff (MN.inc B G)).mpr MN.inverts
  apply (invertsFull_comp_iff j).mp
  rw [← RingHom.comp_assoc,hj,← MN.extend_inc i hi]
  exact (invertsFull_comp_iff _).mpr MN.inverts

theorem restricted_fraction {f : SkewMonoidAlgebra B G →+* D} (h : FullFraction f)
    (i : A →+* B) (hi : ∀ g : G, ∀ a, i (g • a) = g • i a) :
    let j := f.comp (extendMap i hi)
    let e := j.codRestrict (Subfield.closure (Set.range j))
      (fun a => Subfield.subset_closure ⟨a,rfl⟩)
    FullFraction e ∧ HughesFree e := by
  have hu := in_closure (restriction h i hi).1
  exact ⟨hu,universal_hughes hu⟩

end Hughes
end
end FreeCenter
