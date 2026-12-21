module

public import FreeCenter.Initial.Orbits
public import FreeCenter.Word

/-! The parameter evaluations and joint freeness in `con:initial`,
`aux:param`, and `lem:params`. -/

@[expose] public section

namespace FreeCenter.Initial

open SkewGroup FreeAction

noncomputable section

attribute [local instance] onRows onFirst onLetters onLetters_comm


variable {k C G α : Type*} [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α] (T : Tower (rho k C G α))


variable {ι : Type*}

abbrev firstCoeff (k C G α : Type*) [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
    [UniqueProds G] [MulAction G α] :=
  coeffHom k (First k C α) (Moves G)

abbrev coeffShifts (k C G α : Type*) [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
    [UniqueProds G] [MulAction G α] :=
  shifts (inclusion (First k C α) (Moves G))

theorem coeff_exists : ∃ j : CoeffField k C G α →ₐ[k] T.Ω,
    (∀ x, j (firstCoeff k C G α x) = bothMap T (rowsIncl k C α x)) ∧
    ∀ g, j (coeffShifts k C G α g) = (shiftsAll T g : T.Ω) :=
  evaluate ((bothMap T).comp (rowsIncl k C α)) (shiftsAll T) (shifts_first T)
    ((independent T).restrict (rowsIncl k C α).toRingHom)

/-- The map of K used for all parameter families. -/
def coeff := (coeff_exists T).choose

theorem coeff_first (x : First k C α) :
    coeff T (firstCoeff k C G α x) = bothMap T (rowsIncl k C α x) :=
  (coeff_exists T).choose_spec.1 x

theorem coeff_shifts (g : Moves G) :
    coeff T (coeffShifts k C G α g) = (shiftsAll T g : T.Ω) :=
  (coeff_exists T).choose_spec.2 g

def cLift (k C G α : Type*) [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
    [UniqueProds G] [MulAction G α] : (CoeffField k C G α)ˣ :=
  coeffShifts k C G α (1, Multiplicative.ofAdd 1)

theorem coeff_c : coeff T (cLift k C G α) = T.c := by
  rw [cLift, coeff_shifts]
  change ((↑(perms T 1 * T.c ^ (1 : ℤ))) : T.Ω) = _
  rw [map_one, one_mul, zpow_one]

/-- Joint freeness of the two parity representatives for every orbit,
before multiplication by c. -/
theorem b_free (v : ι → FreeGroup α) (hv : Representatives G v) :
    FreeLetters (coeff T) (fun p : ι × Bool => (b T (v p.1) (parity p.2) : T.Ω)) := by
  obtain ⟨j,hj,hg,hf⟩ := orbit_coeff (rowsIncl k C α) (bothMap T) (shiftsAll T)
    (shifts_first T) (independent T) _ (orbit_free v hv) (orbit_action T v)
  have he : j = coeff T := by
    have hh : j.toRingHom = (coeff T).toRingHom := by
      apply RingHom.eq_of_eqOn_of_field_closure_eq_top (generate_of_skew _
        (fractions (First k C α) (Moves G)).generate)
      rintro _ (⟨t, rfl⟩ | ⟨g, rfl⟩)
      · exact (hj _).trans (coeff_first T t).symm
      · exact (hg _).trans (coeff_shifts T g).symm
    exact AlgHom.ext (fun x => DFunLike.congr_fun hh x)
  subst j
  convert hf using 1
  funext p
  rw [orbit_eq]
  simp only [Prod.fst_one, Prod.snd_one, one_word, toAdd_one, mul_zero, add_zero]

theorem y_r (j : ℤ) (v : FreeGroup α) : MulAut.conj T.y (r T j v) = w T j v := by
  induction v using FreeGroup.induction_on with
  | one => simp
  | of e =>
    unfold w r
    rw [mapUnits, mapUnits, MonoidHom.comp_apply, MonoidHom.comp_apply,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    apply Units.ext
    exact (y_action T _).trans (congrArg (bothMap T) (rho_r k C α (j,e)))
  | inv_of e ih => rw [map_inv, map_inv, map_inv, ih]
  | mul u v hu hv => rw [map_mul, map_mul, map_mul, hu, hv]

theorem s_w (j : ℤ) (v : FreeGroup α) : MulAut.conj T.s (w T j v) = w T (j+1) v := by
  induction v using FreeGroup.induction_on with
  | one => simp
  | of e =>
    unfold w
    rw [mapUnits, mapUnits, MonoidHom.comp_apply, MonoidHom.comp_apply,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact Units.ext (theta_w T (j,e))
  | inv_of e ih => rw [map_inv, map_inv, map_inv, ih]
  | mul u v hu hv => rw [map_mul, map_mul, map_mul, hu, hv]

theorem s_r (j : ℤ) (v : FreeGroup α) : MulAut.conj T.s (r T j v) = r T (j+1) v := by
  induction v using FreeGroup.induction_on with
  | one => simp
  | of e =>
    unfold r
    rw [mapUnits, mapUnits, MonoidHom.comp_apply, MonoidHom.comp_apply,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact Units.ext (theta_r T (j,e))
  | inv_of e ih => rw [map_inv, map_inv, map_inv, ih]
  | mul u v hu hv => rw [map_mul, map_mul, map_mul, hu, hv]

def a (v : FreeGroup α) := r T 0 v * (MulAut.conj T.s (r T 0 v))⁻¹
def beta (v : FreeGroup α) := MulAut.conj (r T 0 v) T.c
def U (v : FreeGroup α) := MulAut.conj T.y (beta T v)

/-- The β identity with the actual valuation at r₀. -/
theorem beta_eq (v : FreeGroup α) :
    beta T v = a T v * MulAut.conj T.s (a T v) * T.c := param_beta T.s _

/-- The U identity with the actual valuations at w₀ and w₂. -/
theorem U_eq (v : FreeGroup α) : U T v = b T v 0 * T.c := by
  apply param_U (((Commute.refl T.y).pow_right 2).pow_right 2) (y_r T 0 v)
  change MulAut.conj (T.s ^ 2) (w T 0 v) = w T (0+2) v
  rw [pow_two, map_mul, MulAut.mul_apply, s_w, s_w]
  rfl

theorem U_prev (v : FreeGroup α) : MulAut.conj T.s⁻¹ (U T v) = b T v (-1) * T.c := by
  have he : MulAut.conj T.s T.c = T.c := ((Commute.refl T.s).pow_right 2).mul_inv_cancel
  apply (MulAut.conj T.s).injective
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply, U_eq,
    map_mul, he, b, b, map_mul, map_inv, s_w, s_w]
  rfl

/-- `lem:params`. The two entries at v are U and θ*⁻¹(U), respectively. -/
theorem parameters_free (v : ι → FreeGroup α) (hv : Representatives G v) :
    FreeLetters (coeff T) (fun p : ι × Bool =>
      if p.2 then (MulAut.conj T.s⁻¹ (U T (v p.1)) : T.Ω) else (U T (v p.1) : T.Ω)) := by
  have hf := (b_free T v hv).affine (fun _ => 1) (fun _ => (cLift k C G α : CoeffField k C G α))
    (fun _ => 0) (fun _ => one_ne_zero) (fun _ => Units.ne_zero _)
  simp only [map_one, one_mul, coeff_c, map_zero, add_zero] at hf
  convert hf using 1
  funext p
  rcases p with ⟨i,_ | _⟩
  · exact congrArg Units.val (U_eq T (v i))
  · exact congrArg Units.val (U_prev T (v i))

end
end FreeCenter.Initial
