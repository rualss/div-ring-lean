module

public import FreeCenter.Limit.Identify
public import Mathlib.Data.Nat.EvenOddRec

/-! Embeddings of all translates into E, and the reflection formulas
in `con:segments` and `prop:limit`(a). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I)

theorem tau_shift (m : ℤ) (x : L.E) :
    L.τ ((L.σ ^ m) x) = (L.σ ^ (-m)) (L.τ x) := by
  have he : L.τ * L.σ ^ m * L.τ⁻¹ = L.σ ^ (-m) := by
    change MulAut.conj L.τ (L.σ ^ m) = _
    rw [map_zpow,MulAut.conj_apply,L.dihedral,inv_zpow,zpow_neg]
  rw [← he,AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  exact congrArg (fun y => L.τ ((L.σ^m) y)) (L.τ.symm_apply_apply _).symm

theorem shift_add (i j : ℤ) (x : L.E) :
    (L.σ ^ (i+j)) x = (L.σ ^ i) ((L.σ ^ j) x) := by
  rw [zpow_add,AlgEquiv.mul_apply]

theorem sigma_shift (i : ℤ) (x : L.E) :
    L.σ ((L.σ^i) x) = (L.σ^i) (L.σ x) := by
  have h := (Commute.refl L.σ).zpow_right i
  exact DFunLike.congr_fun h.eq _

def oddCenter (n) := L.left.symm.toAlgHom.comp (L.oddMap n)

theorem left_center (n) (x) : L.left (L.oddCenter n x) = L.oddMap n x :=
  L.left.apply_symm_apply _

theorem odd_left (n) (x) :
    L.σ (L.evenMap (n+1) ((I.edge (2*n+1)).left x)) = L.oddCenter n x := by
  apply L.left.injective
  rw [L.left_sigma,L.left_center,L.right_apply]
  change L.oddMap (n+1) ((I.edge (2*n+2)).right ((I.edge (2*n+1)).left x)) = _
  rw [(I.compat (2*n+1)).other]
  exact L.odd.agree_even n x

theorem odd_right (n) (x) :
    L.evenMap (n+1) ((I.edge (2*n+1)).right x) = L.oddCenter n x := by
  apply L.left.injective
  rw [L.left_center,L.left_apply]
  change L.oddMap (n+1) ((I.edge (2*n+2)).left ((I.edge (2*n+1)).right x)) = _
  rw [I.compat (2*n+1)]
  exact L.odd.agree_even n x

theorem even_left (n) (x) :
    L.oddCenter n ((I.edge (2*n)).left x) = L.evenMap n x := by
  apply L.left.injective
  rw [L.left_center,L.left_apply]

theorem even_right (n) (x) :
    L.oddCenter n ((I.edge (2*n)).right x) = L.σ (L.evenMap n x) := by
  apply L.left.injective
  rw [L.left_center,L.left_sigma,L.right_apply]

theorem odd_theta (n) (x) :
    L.oddCenter n ((I.D (2*n+1)).θ x) = L.σ (L.τ (L.oddCenter n x)) := by
  apply L.left.injective
  rw [L.left_center,L.left_sigma,← L.theta_left,L.left_center]
  exact (L.odd.atLevel n).theta _

theorem even_theta (n) (x) :
    L.evenMap n ((I.D (2*n)).θ x) = L.τ (L.evenMap n x) := (L.even.atLevel n).theta _

/-- Normalize the interval of length n to start at zero. -/
def place (n : ℕ) : (I.D n).E →ₐ[k] L.E :=
  Nat.evenOddRec (P := fun n => (I.D n).E →ₐ[k] L.E)
    ((L.σ ^ (0 : ℤ)).toAlgHom.comp (L.evenMap 0))
    (fun m _ => (L.σ ^ (m : ℤ)).toAlgHom.comp (L.evenMap m))
    (fun m _ => (L.σ ^ (m : ℤ)).toAlgHom.comp (L.oddCenter m)) n

theorem place_even (n) (x) : L.place (2*n) x = (L.σ ^ (n : ℤ)) (L.evenMap n x) := by
  unfold place
  rw [Nat.evenOddRec_even _ _ _ rfl]
  rfl

theorem place_odd (n) (x) : L.place (2*n+1) x = (L.σ ^ (n : ℤ)) (L.oddCenter n x) := by
  unfold place
  rw [Nat.evenOddRec_odd _ _ _ rfl]
  rfl

theorem place_zero (x) : L.place 0 x = L.evenMap 0 x := by
  change L.place (2*0) x = _
  rw [place_even,Int.ofNat_zero,zpow_zero,AlgEquiv.one_apply]

theorem place_left (n) (x) : L.place (n+1) ((I.edge n).left x) = L.place n x := by
  obtain ⟨m,rfl | rfl⟩ := n.even_or_odd'
  · rw [place_odd, L.even_left,L.place_even]
  · change L.place (2*(m+1)) _ = _
    rw [place_even,place_odd, Nat.cast_add,Nat.cast_one,shift_add,zpow_one,L.odd_left]

theorem place_right (n) (x) : L.place (n+1) ((I.edge n).right x) = L.σ (L.place n x) := by
  obtain ⟨m,rfl | rfl⟩ := n.even_or_odd'
  · rw [place_odd,L.even_right,L.place_even,L.sigma_shift]
  · change L.place (2*(m+1)) _ = _
    rw [place_even,place_odd,Nat.cast_add,Nat.cast_one,shift_add,zpow_one,L.odd_right,L.sigma_shift]

theorem place_middle (n) (x) : L.place (n+2) ((I.mid n).e x) = L.σ (L.place n x) := by
  rw [← I.compat n,L.place_left,L.place_right]

theorem place_theta (n) (x) :
    L.place n ((I.D n).θ x) = (L.σ ^ (n : ℤ)) (L.τ (L.place n x)) := by
  obtain ⟨m,rfl | rfl⟩ := n.even_or_odd'
  · rw [place_even,place_even,even_theta,tau_shift,← shift_add]
    congr 2
    omega
  · rw [place_odd,place_odd,odd_theta,tau_shift,← shift_add,
      show ((2*m+1 : ℕ) : ℤ) + -↑m = (m : ℤ)+1 by omega,shift_add,zpow_one]

/-- Embedding of [i,i+n]. -/
def interval (i : ℤ) (n : ℕ) := (L.σ ^ i).toAlgHom.comp (L.place n)

theorem left_face (i n) (x) :
    L.interval i (n+1) ((I.edge n).left x) = L.interval i n x := by
  simp only [interval,AlgHom.comp_apply,place_left]

theorem right_face (i n) (x) :
    L.interval i (n+1) ((I.edge n).right x) = L.interval (i+1) n x := by
  simp only [interval,AlgHom.comp_apply,place_right,AlgEquiv.coe_toAlgHom,shift_add,zpow_one]

theorem translate (i n) (x) : L.σ (L.interval i n x) = L.interval (i+1) n x := by
  simp only [interval,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,shift_add,zpow_one,sigma_shift]

theorem reflect (i n) (x) :
    L.interval i n ((I.D n).θ x) = (L.σ ^ (i+(i+n))) (L.τ (L.interval i n x)) := by
  simp only [interval,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,place_theta,tau_shift]
  rw [← shift_add,← shift_add,show i + (i + (n : ℤ)) + -i = i+n by omega]

end Limits
end
end FreeCenter
