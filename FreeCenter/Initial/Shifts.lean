module

public import FreeCenter.Initial.Action

/-! The two commuting shifts inside Ω for `con:initial`. -/

@[expose] public section

namespace FreeCenter.Initial

open SkewGroup FreeAction

noncomputable section

attribute [local instance] onRows onFirst onLetters onLetters_comm


theorem ad_zpow_shift {D : Type*} [DivisionRing D] {z : Dˣ} {f : ℤ → D} {m : ℤ}
    (h : ∀ j, ad z (f j) = f (j+m)) (n j : ℤ) :
    ad (z^n) (f j) = f (j+m*n) := by
  induction n using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, ad_mul, h, ih, mul_add, mul_one]
    congr 1
    omega
  | pred n ih =>
    have e : ad z⁻¹ (f j) = f (j-m) := by
      apply (ad z).injective
      rw [← ad_mul, mul_inv_cancel, ad_one, h, sub_add_cancel]
    rw [zpow_sub_one, ad_mul, e, ih, mul_sub, mul_one]
    congr 1
    omega

variable {k C G α : Type*} [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α] (T : Tower (rho k C G α))


def bothMap : Both k C α →ₐ[k] T.Ω := T.base.comp (groundMap k C G α)
def perms := mapUnits T.base (permUnits k C G α)

theorem c_comm_perm (g : G) : Commute T.c (perms T g) := by
  apply Units.ext
  exact (ad_eq_iff _ _ _).mp ((T.c_action (permUnits k C G α g)).trans (by
    simp only [rho_perm]; rfl))

def shiftsAll := withPowers (perms T) T.c (c_comm_perm T)

theorem independent : IndependentUnits (bothMap T).toRingHom (shiftsAll T) :=
  (ground_independent k C G α).withPowers T.base T.c
    (T.independent_c.restrict T.i.toRingHom) (c_comm_perm T)

theorem perm_action (g : G) (x : Both k C α) :
    ad (perms T g) (bothMap T x) = bothMap T (g • x) := by
  change ad (perms T g) (T.base (groundMap _ _ _ _ x)) = T.base (groundMap k C G α (g • x))
  rw [← ground_conj, ad_apply', ad_apply', map_mul, map_mul, map_inv₀]
  rfl

theorem y_action (x : Both k C α) :
    ad T.y (bothMap T x) = bothMap T (ρ₀ k C α x) :=
  (T.y_action _).trans (congrArg T.base (rho_base k C G α x))

theorem theta_r (p : Row α) :
    ad T.s (bothMap T (freeVar k C (Rows α) (.inl p))) =
      bothMap T (freeVar k C (Rows α) (.inl (p.1+1,p.2))) := by
  rw [Tower.s, pow_two, ad_mul, y_action, y_action, rho_r, rho_w]

theorem theta_w (p : Row α) :
    ad T.s (bothMap T (freeVar k C (Rows α) (.inr p))) =
      bothMap T (freeVar k C (Rows α) (.inr (p.1+1,p.2))) := by
  rw [Tower.s, pow_two, ad_mul, y_action, y_action, rho_w, rho_r]

theorem shifts_r (g : Moves G) (p : Row α) :
    ad (shiftsAll T g) (bothMap T (freeVar k C (Rows α) (.inl p))) =
      bothMap T (freeVar k C (Rows α) (.inl (g • p))) := by
  let f (j : ℤ) := bothMap T (freeVar k C (Rows α) (.inl (j,p.2)))
  have he (j) : ad T.c (f j) = f (j+2) := by
    unfold f
    rw [Tower.c, pow_two, ad_mul, theta_r, theta_r]
    simp only [add_assoc, show (1 : ℤ)+1 = 2 from rfl]
  change ad (perms T g.1 * T.c ^ g.2.toAdd) (f p.1) = _
  rw [ad_mul, ad_zpow_shift he]
  unfold f
  rw [perm_action, onLetters_var]
  rfl

theorem shifts_w (g : Moves G) (p : Row α) :
    ad (shiftsAll T g) (bothMap T (freeVar k C (Rows α) (.inr p))) =
      bothMap T (freeVar k C (Rows α) (.inr (g • p))) := by
  let f (j : ℤ) := bothMap T (freeVar k C (Rows α) (.inr (j,p.2)))
  have he (j) : ad T.c (f j) = f (j+2) := by
    unfold f
    rw [Tower.c, pow_two, ad_mul, theta_w, theta_w]
    simp only [add_assoc, show (1 : ℤ)+1 = 2 from rfl]
  change ad (perms T g.1 * T.c ^ g.2.toAdd) (f p.1) = _
  rw [ad_mul, ad_zpow_shift he]
  unfold f
  rw [perm_action, onLetters_var]
  rfl

theorem shifts_first (g : Moves G) (t : First k C α) :
    bothMap T (rowsIncl k C α (g • t)) = ad (shiftsAll T g) (bothMap T (rowsIncl k C α t)) := by
  let l := ((bothMap T).comp (rowsIncl k C α)).toRingHom
  let r := l.comp (MulSemiringAction.toRingHom (Moves G) _ g)
  let s := (ad (shiftsAll T g)).toRingHom.comp l
  suffices he : r = s from DFunLike.congr_fun he t
  apply freeField_hom_ext
  · intro a
    change bothMap T (rowsIncl _ _ _ (g • freeCoeff _ _ _ a)) =
      ad (perms T g.1 * T.c ^ g.2.toAdd) (bothMap T (rowsIncl _ _ _ (freeCoeff _ _ _ a)))
    rw [onLetters_coeff, rowsIncl_coeff, ad_mul]
    let x := bothMap T (freeCoeff k C (Rows α) a)
    have h : ad T.c x = x := by
      unfold x
      rw [Tower.c, Tower.s, pow_two, pow_two, ad_mul, ad_mul, ad_mul]
      simp only [y_action, rho_coeff]
    have hc : Commute (T.c : T.Ω) x := (ad_eq_iff _ _ _).mp h
    have e : ad (T.c ^ g.2.toAdd) x = x := (ad_eq_iff _ _ _).mpr (by
      rw [Units.val_zpow_eq_zpow_val]; exact (hc.zpow_left₀ _).eq)
    rw [e, perm_action, onLetters_coeff]
  · intro p
    change bothMap T (rowsIncl _ _ _ (g • freeVar _ _ _ p)) =
      ad _ (bothMap T (rowsIncl _ _ _ (freeVar _ _ _ p)))
    rw [onLetters_var, rowsIncl_var, rowsIncl_var, shifts_r]

end
end FreeCenter.Initial
