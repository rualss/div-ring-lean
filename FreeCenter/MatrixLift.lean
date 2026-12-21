module

public import FreeCenter.MatrixCriterion

/-! Local specializations lift invertible matrices. This gives
the extension criterion for arbitrary universal division rings,
and its exact comparison with `rem:full` at lines 287–288. -/

@[expose] public section

namespace FreeCenter

namespace Specialization

variable {R D K : Type*} [Ring R] [DivisionRing D] [DivisionRing K]
    {i : R →+* D} {j : R →+* K} (P : Specialization i j)
    {I J : Type*}

/-- Independence of the rows indexed by s, with coefficients
multiplying on the left. -/
def Rows (s : Finset I) (A : I → J → D) : Prop :=
  ∀ c : I → D, (∀ l, ∑ r ∈ s, c r * A r l = 0) → ∀ r ∈ s, c r = 0

def reduce (A : I → J → D) (u : I) (v : J) : I → J → D :=
  fun r l => A r l - A r v * (A u v)⁻¹ * A u l

theorem combination (s : Finset I) (A : I → J → D) (u : I) (v : J) (c : I → D) (l : J) :
    (∑ r ∈ s, c r * reduce A u v r l) =
      (∑ r ∈ s, c r * A r l) - (∑ r ∈ s, c r * A r v) * (A u v)⁻¹ * A u l := by
  simp only [reduce,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]

variable [DecidableEq I] {s : Finset I} {u : I} {B : I → J → K}

theorem Rows.pivot (hu : u ∉ s) (h : Rows (insert u s) B) :
    ∃ v, B u v ≠ 0 := by
  by_contra! hz
  have he := h (Pi.single u 1) (fun l => ?_) u (Finset.mem_insert_self _ _)
  · simp at he
  rw [Finset.sum_insert hu,Pi.single_eq_same,hz l,mul_zero,zero_add]
  exact Finset.sum_eq_zero fun r hr => by
    rw [Pi.single_eq_of_ne (show r ≠ u from fun e => hu (e ▸ hr)),zero_mul]

theorem Rows.drop (hu : u ∉ s) (h : Rows (insert u s) B) (v : J) :
    Rows s (reduce B u v) := by
  intro c hc r hr
  let d := (∑ r ∈ s, c r * B r v) * (B u v)⁻¹
  let w := Function.update c u (-d)
  have he (r) (hr : r ∈ s) : w r = c r :=
    Function.update_of_ne (show r ≠ u from fun e => hu (e ▸ hr)) _ _
  have hw (l : J) : ∑ r ∈ insert u s, w r * B r l = 0 := by
    have hh := hc l
    rw [combination,sub_eq_zero] at hh
    have hsum : (∑ r ∈ s, w r * B r l) = ∑ r ∈ s, c r * B r l :=
      Finset.sum_congr rfl fun r hr => by rw [he r hr]
    rw [Finset.sum_insert hu,hsum,hh,show w u = -d from Function.update_self ..,neg_mul]
    exact neg_add_cancel _
  exact (he r hr).symm.trans (h w hw r (Finset.mem_insert_of_mem hr))

theorem rows (s : Finset I) {A : I → J → D} {B : I → J → K}
    (h : ∀ r l, P.Rel (A r l) (B r l)) (hb : Rows s B) : Rows s A := by
  induction s using Finset.induction_on generalizing A B with
  | empty => exact fun _ _ _ h => (Finset.notMem_empty _ h).elim
  | @insert u s hu ih =>
    obtain ⟨v,hv⟩ := hb.pivot hu
    have ha := (h u v).source_ne hv
    have h' (r l) : P.Rel (reduce A u v r l) (reduce B u v r l) := by
      simp only [reduce,sub_eq_add_neg]
      exact (h r l).add (((h r v).mul ((h u v).inv hv)).mul (h u l)).neg
    intro c hc
    have hs (l) : (∑ r ∈ s, c r * A r l) = -(c u * A u l) := by
      have hh := hc l
      rw [Finset.sum_insert hu,add_comm] at hh
      exact eq_neg_of_add_eq_zero_left hh
    have he : ∀ r ∈ s, c r = 0 := by
      apply ih h' (hb.drop hu v) c
      intro l
      rw [combination,hs,hs,neg_mul,mul_inv_cancel_right₀ ha,neg_mul,sub_self]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr'
    · have hh := hc v
      rw [Finset.sum_insert hu,Finset.sum_eq_zero
        (fun a h => by rw [he a h,zero_mul]),add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_right ha
    exact he _ hr'


open Matrix

/-- Elimination using pivot entries that are nonzero in the
target, over arbitrary division rings. -/
theorem lifts_matrices (P : Specialization i j) : LiftsMatrices i j := by
  intro n _ _ M hu
  have hb : Rows Finset.univ (M.map j) := by
    intro c hc r _
    have he : c ᵥ* M.map j = (0 : n → K) ᵥ* M.map j := by
      rw [zero_vecMul]
      exact funext hc
    exact congrFun (Matrix.vecMul_injective_of_isUnit hu he) r
  have ha := P.rows Finset.univ (A := M.map i) (fun r l => P.on_ring (M r l)) hb
  apply unit_of_injective_rows
  rw [injective_iff_map_eq_zero]
  intro c hc
  exact funext fun r => ha c (congrFun hc) r (Finset.mem_univ _)

theorem iff_lifts : Nonempty (Specialization i j) ↔ LiftsMatrices i j :=
  ⟨fun ⟨p⟩ => p.lifts_matrices,fun h => ⟨h.specialization.choose⟩⟩

end Specialization

variable {R D K : Type*} [Ring R] [DivisionRing D] [DivisionRing K] {i : R →+* D}

/-- For arbitrary universal fractions only matrices invertible in
the fractions have to remain invertible in the target. -/
theorem UniversalFraction.extension_iff (hi : UniversalFraction i) (j : R →+* K) :
    (∃ f : D →+* K, f.comp i = j) ↔ LiftsMatrices j i := by
  have hj := Specialization.iff_lifts.mp (hi.specializes j)
  constructor
  · rintro ⟨f,rfl⟩ n _ _ M h
    exact (unit_map_iff f (M.map i)).mpr h
  intro h
  exact ((matrix_criterion hi.generates j).mpr (fun n _ _ M => ⟨h n M,hj n M⟩)).exists

/-- On an arbitrary universal division ring, testing the manuscript's
full-matrix criterion even just with targets D detects exactly the
extra full-matrix property. Sufficiency for *all* target universes
is `FullFraction.exists_extension_iff`. -/
theorem UniversalFraction.criterion_iff (hi : UniversalFraction i) :
    (∀ j : R →+* D, (∃ f : D →+* D, f.comp i = j) ↔ InvertsFull j) ↔ FullFraction i :=
  ⟨fun h => ⟨hi.injective,hi.generates,(h i).mp ⟨RingHom.id _,rfl⟩⟩,
    fun h j => h.exists_extension_iff j⟩

end FreeCenter
