module

public import FreeCenter.Initial.Rows

/-! The two commuting actions used in `con:initial`, and the division
ring before adjoining J and α. -/

@[expose] public section

namespace FreeCenter.Initial

open SkewGroup FreeAction

noncomputable section

abbrev Moves (G : Type*) := G × Multiplicative ℤ

variable (k C G α : Type*) [Field k] [DivisionRing C] [Algebra k C] [Group G] [MulAction G α]

/-- Λ moves the basis subscript only, on both rows. -/
@[instance_reducible] def onRows : MulAction G (Rows α) where
  smul g := Sum.map (fun p => (p.1, g • p.2)) (fun p => (p.1, g • p.2))
  one_smul := by
    rintro (⟨j,a⟩ | ⟨j,a⟩)
    · exact congrArg (fun x => Sum.inl (j,x)) (one_smul G a)
    · exact congrArg (fun x => Sum.inr (j,x)) (one_smul G a)
  mul_smul := by
    intro g h
    rintro (⟨j,a⟩ | ⟨j,a⟩)
    · exact congrArg (fun x => Sum.inl (j,x)) (mul_smul g h a)
    · exact congrArg (fun x => Sum.inr (j,x)) (mul_smul g h a)

/-- On the r row a power of c translates the integer by twice its
exponent, and Λ acts on the basis. -/
@[instance_reducible] def onFirst : MulAction (Moves G) (Row α) where
  smul g p := (p.1 + 2*g.2.toAdd, g.1 • p.2)
  one_smul := by
    rintro ⟨j,a⟩
    exact Prod.ext (show j + 2 * (0 : ℤ) = j from by simp) (one_smul G a)
  mul_smul := by
    rintro ⟨g,n⟩ ⟨h,m⟩ ⟨j,a⟩
    exact Prod.ext (show j + 2 * (n.toAdd + m.toAdd) = j + 2*m.toAdd + 2*n.toAdd by omega)
      (mul_smul g h a)

attribute [local instance] onRows onFirst onLetters onLetters_comm

/-- The order-two exchange with a one-step translation commutes with Λ. -/
theorem rho_commutes (g : G) (x : Both k C α) : ρ₀ k C α (g • x) = g • ρ₀ k C α x := by
  let f := (ρ₀ k C α).toRingEquiv.toRingHom
  let g' := MulSemiringAction.toRingHom G (Both k C α) g
  have he : f.comp g' = g'.comp f := by
    apply freeField_hom_ext
    · intro a
      change ρ₀ k C α (g • freeCoeff _ _ _ a) = g • ρ₀ k C α (freeCoeff _ _ _ a)
      rw [onLetters_coeff, rho_coeff, onLetters_coeff]
    · intro p
      change FreeAction.permuteHom k C (rotate α) (g • freeVar _ _ _ p) =
        g • FreeAction.permuteHom k C (rotate α) (freeVar _ _ _ p)
      rw [onLetters_var, permute_var, permute_var, onLetters_var]
      cases p <;> rfl
  exact DFunLike.congr_fun he x

end

section Abelian

noncomputable section

variable (k C G α : Type*) [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α]

attribute [local instance] onRows onFirst onLetters onLetters_comm

/-- Frac(Cᵣw ⋊ Λ) at line 559. -/
abbrev Ground := FieldOf (Both k C α) G

/-- The canonical map of the combined free field. -/
def groundMap : Both k C α →ₐ[k] Ground k C G α := coeffHom k _ _

/-- Group units in the ground field. -/
def permUnits : G →* (Ground k C G α)ˣ := shifts (inclusion _ _)

theorem ground_independent : IndependentUnits (groundMap k C G α).toRingHom (permUnits k C G α) :=
  independent _ (fractions _ _).injective

theorem ground_conj (g : G) (t : Both k C α) :
    ad (permUnits k C G α g) (groundMap k C G α t) = groundMap k C G α (g • t) :=
  (shift_action _ _ _).symm

def rho : Ground k C G α ≃ₐ[k] Ground k C G α :=
  (automorphism (ρ₀ k C α) (rho_commutes k C G α)).choose

theorem rho_base (x : Both k C α) :
    rho k C G α (groundMap k C G α x) = groundMap k C G α (ρ₀ k C α x) :=
  (automorphism (ρ₀ k C α) (rho_commutes k C G α)).choose_spec.1 x

theorem rho_perm (g : G) :
    rho k C G α (permUnits k C G α g) = permUnits k C G α g :=
  (automorphism (ρ₀ k C α) (rho_commutes k C G α)).choose_spec.2 g

/-- A concrete choice of the extension in `con:initial`. -/
def initialTower : Tower (rho k C G α) := Classical.choice (tower_exists _)

/-- The skew fractions of Cᵣ with both the Λ and the c action. -/
abbrev CoeffField := FieldOf (First k C α) (Moves G)

end
end Abelian

end FreeCenter.Initial
