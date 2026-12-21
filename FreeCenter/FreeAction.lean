module

public import FreeCenter.SkewMaps

/-! Actions on free division rings, for `lem:coeff` and `con:initial`. -/

@[expose] public section

namespace FreeCenter

variable {k G A B ι : Type*} [Field k] [Group G] [DivisionRing A] [DivisionRing B]
  [Algebra k A] [Algebra k B]

theorem SkewGroup.Fixes.smulComm [MulSemiringAction G A] (h : SkewGroup.Fixes k G A) :
    SMulCommClass G k A :=
  ⟨fun g c x => by rw [Algebra.smul_def, smul_mul', h, ← Algebra.smul_def]⟩

theorem freeField_hom_ext {S : Type*} [Semiring S] {f g : FreeField k A ι →+* S}
    (hc : ∀ a, f (freeCoeff k A ι a) = g (freeCoeff k A ι a))
    (hl : ∀ j, f (freeVar k A ι j) = g (freeVar k A ι j)) : f = g := by
  apply RingHom.eq_of_eqOn_of_field_closure_eq_top (show Subfield.closure _ = ⊤ from
    freeVar_generates k A ι)
  rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
  · exact hc _
  · exact hl _

/-- A coefficient embedding and a free substitution determine a unique
k-embedding of free division rings. -/
noncomputable def FreeLetters.lift {i : A →ₐ[k] B} {x : ι → B} (h : FreeLetters i x) :
    FreeField k A ι →ₐ[k] B := h.embedding.choose

theorem FreeLetters.lift_coeff {i : A →ₐ[k] B} {x : ι → B} (h : FreeLetters i x) (t : A) :
    h.lift (freeCoeff k A ι t) = i t := h.embedding.choose_spec.1 t

theorem FreeLetters.lift_letter {i : A →ₐ[k] B} {x : ι → B} (h : FreeLetters i x) (j : ι) :
    h.lift (freeVar k A ι j) = x j := h.embedding.choose_spec.2.1 j

namespace FreeAction

noncomputable section

variable (k G A ι : Type*) [Field k] [Group G] [DivisionRing A] [Algebra k A]
  [MulSemiringAction G A] [SMulCommClass G k A] [MulAction G ι]

local notation "F" => FreeField k A ι

def move (g : G) : F →ₐ[k] F :=
  (((freeVar_free k A ι).reindex (g • ·) (MulAction.injective g)).mono
    (MulSemiringAction.toAlgEquiv k A g).toAlgHom).lift

theorem move_coeff (g : G) (x : A) : move k G A ι g (freeCoeff k A ι x) =
    freeCoeff k A ι (g • x) := FreeLetters.lift_coeff _ _

theorem move_var (g : G) (j : ι) : move k G A ι g (freeVar k A ι j) =
    freeVar k A ι (g • j) := FreeLetters.lift_letter _ _

/-- Permutations of arbitrary index sets, also allowing a nontrivial
action on the coefficient division ring. -/
@[instance_reducible] def action : MulSemiringAction G F where
  smul g x := move k G A ι g x
  one_smul x := by
    have he : (move k G A ι 1).toRingHom = RingHom.id F := by
      apply freeField_hom_ext
      · intro t; exact (move_coeff _ _ _ _ _ t).trans (congrArg _ (one_smul _ _))
      · intro t; exact (move_var _ _ _ _ _ t).trans (congrArg _ (one_smul _ _))
    exact DFunLike.congr_fun he x
  mul_smul g h x := by
    have he : (move k G A ι (g*h)).toRingHom =
        (move k G A ι g).toRingHom.comp (move k G A ι h).toRingHom := by
      apply freeField_hom_ext
      · intro t
        change move _ _ _ _ _ _ = move _ _ _ _ _ (move _ _ _ _ _ _)
        rw [move_coeff, move_coeff, move_coeff, mul_smul]
      · intro t
        change move _ _ _ _ _ _ = move _ _ _ _ _ (move _ _ _ _ _ _)
        rw [move_var, move_var, move_var, mul_smul]
    exact DFunLike.congr_fun he x
  smul_zero g := map_zero (move k G A ι g)
  smul_one g := map_one (move k G A ι g)
  smul_add g := map_add (move k G A ι g)
  smul_mul g := map_mul (move k G A ι g)

attribute [local instance] action

theorem smul_coeff (g : G) (x : A) : g • freeCoeff k A ι x = freeCoeff k A ι (g • x) :=
  move_coeff _ _ _ _ _ _

theorem smul_var (g : G) (x : ι) : g • freeVar k A ι x = freeVar k A ι (g • x) :=
  move_var _ _ _ _ _ _

theorem smulComm : SMulCommClass G k F :=
  (show SkewGroup.Fixes k G F from fun g => (move k G A ι g).commutes).smulComm

end
end FreeAction

/-- The left shift on only the first index, as in `lem:coeff`. -/
@[instance_reducible] def firstShift (G ι : Type*) [Group G] : MulAction G (G × ι) where
  smul g p := (g * p.1, p.2)
  one_smul x := Prod.ext (one_mul x.1) rfl
  mul_smul g h x := Prod.ext (mul_assoc g h x.1) rfl

end FreeCenter
