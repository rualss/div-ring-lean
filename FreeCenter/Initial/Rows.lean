module

public import FreeCenter.Initial.Tower
public import FreeCenter.ParameterWords

/-! The two simultaneous free rows, the coefficient embeddings and
the indicated permutations in `con:initial`, lines 546–563. -/

@[expose] public section

namespace FreeCenter

noncomputable section

namespace FreeAction

variable (k C : Type*) [Field k] [DivisionRing C] [Algebra k C] {ι : Type*}

def permuteHom (e : Equiv.Perm ι) : FreeField k C ι →ₐ[k] FreeField k C ι :=
  ((freeVar_free k C ι).reindex e e.injective).lift

theorem permute_coeff (e : Equiv.Perm ι) (a : C) :
    permuteHom k C e (freeCoeff k C ι a) = freeCoeff k C ι a :=
  FreeLetters.lift_coeff _ _

theorem permute_var (e : Equiv.Perm ι) (j : ι) :
    permuteHom k C e (freeVar k C ι j) = freeVar k C ι (e j) :=
  FreeLetters.lift_letter _ _

def permute (e : Equiv.Perm ι) : FreeField k C ι ≃ₐ[k] FreeField k C ι :=
  AlgEquiv.ofBijective (permuteHom k C e) ⟨(permuteHom k C e).toRingHom.injective, by
    rw [show (permuteHom k C e : FreeField k C ι → FreeField k C ι) =
      (permuteHom k C e).toRingHom from rfl, ← RingHom.fieldRange_eq_top_iff]
    apply top_unique
    rw [← freeVar_generates k C ι]
    apply Subfield.closure_le.mpr
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · exact RingHom.mem_fieldRange.mpr ⟨_, permute_coeff _ _ _ a⟩
    · exact RingHom.mem_fieldRange.mpr ⟨_, (permute_var k C e (e.symm j)).trans
        (congrArg _ (e.apply_symm_apply _))⟩⟩

@[instance_reducible] def trivial (G C : Type*) [Group G] [DivisionRing C] :
    MulSemiringAction G C where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_one _ := rfl
  smul_add _ _ _ := rfl
  smul_mul _ _ _ := rfl

/-- An action by permutations of the letter indices fixing C. -/
@[instance_reducible] def onLetters (G ι : Type*) [Group G] [MulAction G ι] :
    MulSemiringAction G (FreeField k C ι) := by
  let _ := trivial G C
  let _ : SMulCommClass G k C := ⟨fun _ _ _ => rfl⟩
  exact action k G C ι

variable (G : Type*) [Group G] [MulAction G ι]
attribute [local instance] onLetters

theorem onLetters_coeff (g : G) (a : C) :
    g • freeCoeff k C ι a = freeCoeff k C ι a := by
  let _ := trivial G C
  have : SMulCommClass G k C := ⟨fun _ _ _ => rfl⟩
  exact move_coeff k G C ι g a

theorem onLetters_var (g : G) (j : ι) :
    g • freeVar k C ι j = freeVar k C ι (g • j) := by
  let _ := trivial G C
  have : SMulCommClass G k C := ⟨fun _ _ _ => rfl⟩
  exact move_var k G C ι g j

theorem onLetters_comm (ι : Type*) [MulAction G ι] : SMulCommClass G k (FreeField k C ι) := by
  apply SkewGroup.Fixes.smulComm
  intro g a
  rw [← (freeCoeff k C ι).commutes, onLetters_coeff]

end FreeAction

namespace Initial

abbrev Row (α : Type*) := ℤ × α
abbrev Rows (α : Type*) := Row α ⊕ Row α

def rotate (α : Type*) : Equiv.Perm (Rows α) where
  toFun := Sum.elim (fun p => .inr p) (fun p => .inl (p.1+1,p.2))
  invFun := Sum.elim (fun p => .inr (p.1-1,p.2)) (fun p => .inl p)
  left_inv := by rintro (p | p) <;> simp
  right_inv := by rintro (p | p) <;> simp

variable (k C G α : Type*) [Field k] [DivisionRing C] [Algebra k C]

abbrev First := FreeField k C (Row α)
abbrev Both := FreeField k C (Rows α)

def rowsIncl : First k C α →ₐ[k] Both k C α :=
  ((freeVar_free k C (Rows α)).reindex Sum.inl Sum.inl_injective).lift

theorem rowsIncl_coeff (a : C) :
    rowsIncl k C α (freeCoeff k C (Row α) a) = freeCoeff k C (Rows α) a :=
  FreeLetters.lift_coeff _ _

theorem rowsIncl_var (x : Row α) :
    rowsIncl k C α (freeVar k C (Row α) x) = freeVar k C (Rows α) (.inl x) :=
  FreeLetters.lift_letter _ _

/-- The second family is free over the whole division ring generated
by the first. -/
theorem w_free : FreeLetters (rowsIncl k C α)
    (fun p : Row α => freeVar k C (Rows α) (.inr p)) := by
  apply (FreeLetters.stages_iff _ _ (rowsIncl k C α) _ (freeVar_generates k C (Row α))).mp _ |>.2
  have he : (rowsIncl k C α).comp (freeCoeff k C (Row α)) = freeCoeff k C (Rows α) :=
    AlgHom.ext (rowsIncl_coeff _ _ _)
  rw [he]
  convert freeVar_free k C (Rows α) using 1
  funext p
  cases p with
  | inl a => exact rowsIncl_var _ _ _ _
  | inr _ => rfl

def ρ₀ := FreeAction.permute k C (rotate α)

theorem rho_coeff (a : C) : ρ₀ k C α (freeCoeff k C (Rows α) a) = freeCoeff k C (Rows α) a :=
  FreeAction.permute_coeff _ _ _ _

theorem rho_r (p : Row α) : ρ₀ k C α (freeVar k C (Rows α) (.inl p)) =
    freeVar k C (Rows α) (.inr p) := FreeAction.permute_var _ _ _ _

theorem rho_w (p : Row α) : ρ₀ k C α (freeVar k C (Rows α) (.inr p)) =
    freeVar k C (Rows α) (.inl (p.1+1,p.2)) := FreeAction.permute_var _ _ _ _

end Initial
end
end FreeCenter
