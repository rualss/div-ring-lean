module

public import FreeCenter.Recovery.OnePlus
public import FreeCenter.Graph.Normal

/-! Common setup for A and C, `aux:reduction`, `lem:subnormal`.
G here denotes the domain before factoring out scalars, i.e. N
in the proof in §10. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Recovery

open scoped commutatorElement

variable {k D G V L : Type*} [Field k] [DivisionRing D] [Algebra k D] [Group G]
    [DivisionRing V] [Algebra k V] [DivisionRing L]


/-- The group, its inclusion in the source division ring, and its
specified projective representation. -/
structure Setting (k D G L : Type*) [Field k] [DivisionRing D] [Algebra k D] [Group G]
    [DivisionRing L] where
  inc : G →* Dˣ
  faithful : Function.Injective inc
  center : Subgroup.center Dˣ = Scalars k D
  Φ : G →* ProjectiveUnits L
  kernel : ∀ x, Φ x = 1 ↔ inc x ∈ Scalars k D
  divisible : GeneratedByDivisibleElements G
  almost : AlmostSubnormal Φ.range

/-- An embedded EC division ring, with all units in the domain. -/
structure Component (k V : Type*) [Field k] [DivisionRing V] [Algebra k V]
    [Algebra k D] (ι : G →* Dˣ) where
  i : V →ₐ[k] D
  j : Vˣ →* G
  units : ∀ x, ι (j x) = umap i x
  ec : EC k V
  trans : ∃ t : Vˣ, TransUnit k t

namespace Setting

variable (S : Setting k D G L)

def full : Subgroup Lˣ := S.Φ.range.comap (project L)

theorem subnormal : S.Φ.range.IsSubnormal ∧ S.full.IsSubnormal :=
  S.divisible.subnormal_range_and_comap S.Φ S.almost (project L)

theorem ker_central : S.Φ.ker ≤ Subgroup.center G := by
  intro x hx
  have hc := (S.kernel _).mp hx
  rw [← S.center] at hc
  apply Subgroup.mem_center_iff.mpr
  intro y
  exact S.faithful (by rw [map_mul,map_mul,Subgroup.mem_center_iff.mp hc])

theorem equal {x y : G} : S.Φ x = S.Φ y ↔ S.inc x * (S.inc y)⁻¹ ∈ Scalars k D := by
  rw [← map_inv,← map_mul,← S.kernel,map_mul,map_inv,mul_inv_eq_one]

theorem centralizer {x y : G}
    {a b : G} (ha : Commute (S.Φ x) (S.Φ a)) (hb : Commute (S.Φ x) (S.Φ b))
    (he : ⁅a,b⁆ = y) : Commute x y :=
  he ▸ CentralKernel.comm_lift S.ker_central ha hb

variable (P : Component k V S.inc)

theorem restricted_kernel (x : Vˣ) : S.Φ (P.j x) = 1 ↔ x ∈ Scalars k V := by
  rw [S.kernel,P.units]
  constructor
  · intro hm
    obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp
      (show P.i x ∈ (algebraMap k D).fieldRange from hm)
    exact RingHom.mem_fieldRange.mpr ⟨a,P.i.toRingHom.injective ((P.i.commutes _).trans ha)⟩
  · rintro ⟨a,ha⟩
    exact RingHom.mem_fieldRange.mpr ⟨a,(P.i.commutes _).symm.trans (congrArg P.i ha)⟩

theorem lift_exists : ∃! φ : Vˣ →* Lˣ, (project L).comp φ = S.Φ.comp P.j := by
  obtain ⟨_,ht⟩ := P.trans
  exact P.ec.projective_lift ht _

def lift : Vˣ →* Lˣ := (S.lift_exists P).exists.choose

theorem lift_eq : (project L).comp (S.lift P) = S.Φ.comp P.j :=
  (S.lift_exists P).exists.choose_spec

theorem project_lift (x : Vˣ) : project L (S.lift P x) = S.Φ (P.j x) :=
  DFunLike.congr_fun (S.lift_eq P) x

theorem in_full (x : Vˣ) : S.lift P x ∈ S.full := ⟨P.j x,(S.project_lift P x).symm⟩

theorem lift_scalar (x : Vˣ) : S.lift P x ∈ Subgroup.center Lˣ ↔ x ∈ Scalars k V := by
  rw [← S.restricted_kernel P,← S.project_lift P]
  exact (QuotientGroup.eq_one_iff _).symm

theorem lift_ne (x : Vˣ) (hx : TransUnit k x) : S.lift P x ≠ 1 :=
  fun h => transcendental_not_scalar (show Transcendental k (x : V) from hx)
    ((S.lift_scalar P x).mp (by rw [h]; exact one_mem _))

theorem oneplus {x : Vˣ} (hx : TransUnit k x) :
    ∃ a ∈ S.full, (a : L) = 1 + S.lift P x :=
  Recovery.oneplus P.ec (S.lift_ne P) S.subnormal.2 (S.in_full P) hx

end Setting
end Recovery
end
end FreeCenter
