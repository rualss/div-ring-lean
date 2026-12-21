module

public import FreeCenter.Fields.Data

/-! The ring and unit amalgams, and the skew rules inside R.
See `aux:ring`, `lem:amalgam`, `prop:division`(a). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


def j₀ : T.Aˣ →* T.Rˣ := Units.map T.i₀.toMonoidHom
def j₁ : T.Bˣ →* T.Rˣ := Units.map T.i₁.toMonoidHom
def j : T.Eˣ →* T.Rˣ := Units.map T.i.toMonoidHom

theorem j₀_val (x) : (T.j₀ x : T.R) = T.i₀ x := rfl
theorem j₁_val (x) : (T.j₁ x : T.R) = T.i₁ x := rfl
theorem j_val (x) : (T.j x : T.R) = T.i x := rfl

theorem j_left (x : T.Eˣ) : T.j₀ (umap T.f x) = T.j x := rfl
theorem j_right (x : T.Eˣ) : T.j₁ (umap T.g x) = T.j x := Units.ext (T.i_right x)

def factorGroup : Bool → Type u
  | false => T.Aˣ
  | true => T.Bˣ

instance (i : Bool) : Group (T.factorGroup i) := by
  cases i
  · exact inferInstanceAs (Group T.Aˣ)
  · exact inferInstanceAs (Group T.Bˣ)

def toFactor : ∀ i, T.Eˣ →* T.factorGroup i
  | false => umap T.f
  | true => umap T.g

def fromFactor : ∀ i, T.factorGroup i →* T.Rˣ
  | false => T.j₀
  | true => T.j₁

theorem factor_diagram (i : Bool) : (T.fromFactor i).comp (T.toFactor i) = T.j := by
  cases i
  · rfl
  · exact MonoidHom.ext T.j_right

theorem unit_range {A : Type*} [DivisionRing A] (i : A →+* T.R) (x : T.Rˣ) :
    x ∈ (Units.map i.toMonoidHom).range ↔ (x : T.R) ∈ i.range := by
  constructor
  · rintro ⟨a,rfl⟩
    exact i.mem_range_self _
  · rintro ⟨a,ha⟩
    have hn : a ≠ 0 := fun h => x.ne_zero (ha.symm.trans (h ▸ map_zero _))
    exact ⟨Units.mk0 a hn,Units.ext ha⟩

theorem factor_range (i : Bool) (x : T.Rˣ) :
    x ∈ (T.fromFactor i).range ↔ (x : T.R) ∈ T.alt.P.side i := by
  cases i
  · exact T.unit_range _ _
  · exact T.unit_range _ _

/-- `prop:division`(a) including the exact maps on both factors. -/
def unitAmalgam : Monoid.PushoutI T.toFactor ≃* T.Rˣ :=
  MulEquiv.ofBijective (Monoid.PushoutI.lift T.fromFactor T.j T.factor_diagram)
    (T.alt.units_pushout _ _ T.factor_diagram (by
      rintro (_ | _)
      · exact Units.map_injective (f := T.i₀.toMonoidHom) T.i₀.injective
      · exact Units.map_injective (f := T.i₁.toMonoidHom) T.i₁.injective) T.factor_range)

theorem unitAmalgam_of (i) (x) : T.unitAmalgam (Monoid.PushoutI.of i x) = T.fromFactor i x :=
  Monoid.PushoutI.lift_of T.fromFactor T.j T.factor_diagram x

theorem generates_units (H : Subgroup T.Rˣ) (ha : ∀ x, T.j₀ x ∈ H)
    (hb : ∀ x, T.j₁ x ∈ H) : H = ⊤ := by
  apply top_unique
  rw [← T.alt.factors_top]
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨i,hi⟩
  obtain ⟨a,rfl⟩ := (T.factor_range _ _).mpr hi
  cases i
  · exact ha _
  · exact hb _

def s := T.j₀ T.s₀
def s' := T.j₁ T.s₁
def t := T.s' * T.s⁻¹

theorem square_s : T.s ^ 2 = T.j T.c := by
  rw [s,← map_pow,← T.square₀,j_left]

theorem square_s' : T.s' ^ 2 = T.j T.c := by
  rw [s',← map_pow,← T.square₁,j_right]

theorem ts : T.t*T.s = T.s' := inv_mul_cancel_right _ _

theorem reflect_t : MulAut.conj T.s T.t = T.t⁻¹ := by
  have he : T.t*T.s*T.t*T.s = T.s*T.s := by
    rw [← pow_two T.s,mul_assoc _ T.t,T.ts,← pow_two,T.square_s',T.square_s]
  have h : T.s*T.t = T.t⁻¹*T.s := by
    apply eq_inv_mul_iff_mul_eq.mpr
    rw [← mul_assoc]
    exact mul_right_cancel he
  rw [MulAut.conj_apply,h,mul_inv_cancel_right]

theorem exchange_s (x : T.E) : (T.s : T.R) * T.i x = T.i (T.τ x) * T.s :=
  T.alt.exchange false x

theorem exchange_s' (x : T.E) : (T.s' : T.R) * T.i x = T.i (T.σ (T.τ x)) * T.s' :=
  T.alt.exchange true x

theorem exchange_t (x : T.E) : (T.t : T.R) * T.i x = T.i (T.σ x) * T.t := by
  have h := T.exchange_s (T.τ.symm x)
  have he := T.exchange_s' (T.τ.symm x)
  rw [AlgEquiv.apply_symm_apply] at h he
  apply (Units.mul_left_inj T.s).mp
  rw [mul_assoc, ← h, ← mul_assoc,← Units.val_mul,T.ts, he,mul_assoc,← Units.val_mul,T.ts]

theorem fixed_t (x : T.E) (h : T.σ x = x) : Commute (T.t : T.R) (T.i x) :=
  (T.exchange_t x).trans (by rw [h])

theorem conj_s (x : T.Eˣ) : MulAut.conj T.s (T.j x) = T.j (umap T.τ.toAlgHom x) := by
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
  exact Units.ext (T.exchange_s _)

theorem conj_t (x : T.Eˣ) : MulAut.conj T.t (T.j x) = T.j (umap T.σ.toAlgHom x) := by
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
  exact Units.ext (T.exchange_t _)

/-- The two bases from `lem:amalgam`, on the same indexing of
alternating words of either type and the unique empty word. -/
theorem bases :
    let _ := T.alt.scalar
    let _ := T.alt.leftModule
    (∃ b : Module.Basis Alternating.Index T.E T.R, ∀ j, b j = T.alt.basisWord j) ∧
    ∃ b : Module.Basis Alternating.Index T.Eᵐᵒᵖ T.R, ∀ j, b j = T.alt.basisWord j :=
  ⟨T.alt.left_basis,T.alt.right_basis⟩

end Twins
end
end FreeCenter
