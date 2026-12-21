module

public import FreeCenter.Limit.Unions

/-! Identification of the even subfields of the two centered unions,
the shift, and the dihedral identities in `prop:limit`(a,b,d). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I)

abbrev evenMap (n : ℕ) : (I.D (2*n)).E →ₐ[k] L.E := (L.even.atLevel n).e
abbrev oddMap (n : ℕ) : (I.D (2*n+1)).E →ₐ[k] L.B₁.E := (L.odd.atLevel n).e

theorem left_exists : ∃ l : L.E ≃ₐ[k] L.B₁.E,
    ∀ n x, l (L.evenMap n x) = L.oddMap n ((I.edge (2*n)).left x) := by
  let a := fun n => (L.oddMap n).comp (I.edge (2*n)).left
  have hc (n x) : a (n+1) ((I.mid (2*n)).e x) = a n x := by
    change L.oddMap (n+1) ((I.edge (2*n+2)).left ((I.mid (2*n)).e x)) = _
    rw [← (I.compat _).other, I.compat (2*n+1)]
    exact L.odd.agree_even n _
  obtain ⟨l,hl⟩ := L.even.descend a hc
  have hs : Function.Surjective l := by
    intro x
    obtain ⟨n,y,rfl⟩ := L.odd.cover_even x
    refine ⟨L.evenMap (n+1) ((I.edge (2*n+1)).right y),?_⟩
    rw [hl]
    change L.oddMap (n+1) ((I.edge (2*n+2)).left ((I.edge (2*n+1)).right y)) = _
    rw [I.compat (2*n+1)]
    exact L.odd.agree_even n _
  exact ⟨AlgEquiv.ofBijective l ⟨l.toRingHom.injective,hs⟩,hl⟩

theorem right_exists : ∃ l : L.E ≃ₐ[k] L.B₁.E,
    ∀ n x, l (L.evenMap n x) = L.oddMap n ((I.edge (2*n)).right x) := by
  let a := fun n => (L.oddMap n).comp (I.edge (2*n)).right
  have hc (n x) : a (n+1) ((I.mid (2*n)).e x) = a n x := by
    change L.oddMap (n+1) ((I.edge (2*n+2)).right ((I.mid (2*n)).e x)) = _
    rw [← I.compat (2*n), (I.compat (2*n+1)).other]
    exact L.odd.agree_even n _
  obtain ⟨l,hl⟩ := L.even.descend a hc
  have hs : Function.Surjective l := by
    intro x
    obtain ⟨n,y,rfl⟩ := L.odd.cover_even x
    refine ⟨L.evenMap (n+1) ((I.edge (2*n+1)).left y),?_⟩
    rw [hl]
    change L.oddMap (n+1) ((I.edge (2*n+2)).right ((I.edge (2*n+1)).left y)) = _
    rw [(I.compat (2*n+1)).other]
    exact L.odd.agree_even n _
  exact ⟨AlgEquiv.ofBijective l ⟨l.toRingHom.injective,hs⟩,hl⟩

def left := L.left_exists.choose
def right := L.right_exists.choose

theorem left_apply (n) (x) : L.left (L.evenMap n x) =
    L.oddMap n ((I.edge (2*n)).left x) := L.left_exists.choose_spec n x
theorem right_apply (n) (x) : L.right (L.evenMap n x) =
    L.oddMap n ((I.edge (2*n)).right x) := L.right_exists.choose_spec n x

def σ := L.right.trans L.left.symm
abbrev τ := L.B₀.θ
abbrev c := L.B₀.c

theorem left_sigma (x) : L.left (L.σ x) = L.right x := L.left.apply_symm_apply _

theorem theta_left (x : L.E) : L.B₁.θ (L.left x) = L.right (L.τ x) := by
  obtain ⟨n,y,rfl⟩ := L.even.cover_even x
  change L.B₁.θ (L.left (L.evenMap n y)) = L.right (L.τ (L.evenMap n y))
  rw [left_apply,← (L.even.atLevel n).theta, right_apply,
    ← (L.odd.atLevel n).theta,Piece.Edge.theta_left]

theorem theta_right (x : L.E) : L.B₁.θ (L.right x) = L.left (L.τ x) := by
  obtain ⟨n,y,rfl⟩ := L.even.cover_even x
  change L.B₁.θ (L.right (L.evenMap n y)) = L.left (L.τ (L.evenMap n y))
  rw [right_apply,← (L.even.atLevel n).theta,left_apply,
    ← (L.odd.atLevel n).theta,Piece.Edge.theta_right]

theorem tau_sigma (x : L.E) : L.τ (L.σ x) = L.σ.symm (L.τ x) := by
  apply L.right.injective
  rw [← L.theta_left,L.left_sigma,L.theta_right]
  exact (L.right.apply_symm_apply _).symm

theorem tau_sq (x : L.E) : L.τ (L.τ x) = ad L.c x := L.B₀.theta_sq x

theorem dihedral : (L.τ * L.σ * L.τ⁻¹) = L.σ⁻¹ := by
  apply AlgEquiv.ext
  intro x
  change L.τ (L.σ (L.τ.symm x)) = L.σ.symm x
  rw [tau_sigma,AlgEquiv.apply_symm_apply]

theorem left_c : umap L.left.toAlgHom L.c = L.B₁.c := by
  rw [show L.c = _ from (L.even.atLevel 0).square.symm]
  apply Units.ext
  rw [umap_val,umap_val,AlgEquiv.coe_toAlgHom,left_apply]
  exact congrArg Units.val ((congrArg (umap (L.oddMap 0))
    (I.edge (2*0)).square).trans (L.odd.atLevel 0).square)

theorem right_c : umap L.right.toAlgHom L.c = L.B₁.c := by
  rw [show L.c = _ from (L.even.atLevel 0).square.symm]
  apply Units.ext
  rw [umap_val,umap_val,AlgEquiv.coe_toAlgHom,right_apply]
  exact congrArg Units.val ((congrArg (umap (L.oddMap 0))
    (I.edge (2*0)).right_square).trans (L.odd.atLevel 0).square)

theorem sigma_c : L.σ L.c = L.c := by
  apply L.left.injective
  rw [left_sigma]
  exact congrArg Units.val (L.right_c.trans L.left_c.symm)

def inc₁ : L.E →ₐ[k] L.B₁.D := L.B₁.inc.comp L.left.toAlgHom

theorem range₁ : L.inc₁.toRingHom.fieldRange = L.B₁.G.even := by
  rw [← L.B₁.even]
  ext x
  rw [RingHom.mem_fieldRange,RingHom.mem_fieldRange]
  refine ⟨fun ⟨a,ha⟩ => ⟨L.left a,ha⟩,?_⟩
  rintro ⟨a,rfl⟩
  exact ⟨L.left.symm a,congrArg L.B₁.inc (L.left.apply_symm_apply _)⟩

theorem square₁ : umap L.inc₁ L.c = L.B₁.s^2 := by
  rw [inc₁,umap_comp,left_c,Piece.inc_c]

theorem action₁ (x : L.E) : ad L.B₁.s (L.inc₁ x) = L.inc₁ (L.σ (L.τ x)) := by
  change ad L.B₁.s (L.B₁.inc (L.left x)) = L.B₁.inc (L.left _)
  rw [← Piece.inc_theta,L.theta_left,L.left_sigma]

/-- `prop:limit`(d), for the same E mapped to the second union. -/
theorem limit₁ : EC k L.E ∧ EC k L.B₁.D ∧ RingElementary L.inc₁.toRingHom ∧
    ∃ e : L.E ≃+* L.B₁.D, ∀ a : k, e (algebraMap k L.E a) = algebraMap k L.B₁.D a :=
  L.graded₁.limit_of_even _ L.range₁ L.inc₁.commutes L.B₁.odd L.B₁.s.ne_zero

end Limits
end
end FreeCenter
