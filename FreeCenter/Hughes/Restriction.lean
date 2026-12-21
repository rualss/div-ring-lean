module

public import FreeCenter.Hughes.Result

/-! Literal invariant subfields and the infinite cyclic quotient
case of Hughes freeness (`rem:L537`). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


open SkewGroup

variable {G A D : Type*} [Group G] [DivisionRing A] [DivisionRing D]
    [MulSemiringAction G A]
local notation "R" => SkewMonoidAlgebra A G

@[instance_reducible] def subAction (K : Subfield A) (hs : ∀ g : G, ∀ a ∈ K, g • a ∈ K) :
    MulSemiringAction G K where
  smul g x := ⟨g • x.val,hs g x.val x.prop⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)
  smul_mul g x y := Subtype.ext (smul_mul' g x.val y.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_one g := Subtype.ext (smul_one g)

theorem invariant [IsFreeGroup G] {f : R →+* D} (h : FullFraction f)
    (K : Subfield A) (hs : ∀ g : G, ∀ a ∈ K, g • a ∈ K) :
    let _ := subAction K hs
    let j := f.comp (extendMap K.subtype (fun (_ : G) _ => rfl))
    let e := j.codRestrict (Subfield.closure (Set.range j))
      (fun a => Subfield.subset_closure ⟨a,rfl⟩)
    FullFraction e ∧ HughesFree e := by
  let _ := subAction K hs
  exact restricted_fraction h K.subtype (fun (_ : G) _ => rfl)

/-- Take a cyclic quotient of any subgroup and a lift t of its
positive generator. Independence is over the division closure of
the original kernel ring inside the *same* universal field. -/
theorem cyclic [IsFreeGroup G] {f : R →+* D} (h : FullFraction f) (H : Subgroup G)
    (π : H →* Multiplicative ℤ) (t : H) (ht : π t = Multiplicative.ofAdd 1)
    (s : Finset ℤ) (v : ℤ → D)
    (hv : ∀ j ∈ s, v j ∈ piece f (π.ker.map H.subtype))
    (he : ∑ j ∈ s, v j * (shifts f t.val : D)^j = 0 ∨
      ∑ j ∈ s, (shifts f t.val : D)^j * v j = 0) : ∀ j ∈ s, v j = 0 := by
  apply universal_hughes h _ _ _ _ _ hv he
  intro n hn
  obtain ⟨a,ha,he⟩ := hn
  have he' : a = t^n := Subtype.ext he
  change π a = 1 at ha
  rw [he',map_zpow,ht] at ha
  simpa using congrArg Multiplicative.toAdd ha

end Hughes
end
end FreeCenter
