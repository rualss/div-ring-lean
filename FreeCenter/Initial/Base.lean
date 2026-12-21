module

public import FreeCenter.Initial.Coefficients
public import FreeCenter.Intervals.Positive

/-! The empty interval K ⊕ Ks, point Ω, and the actual starting
data for `con:segments` and `lem:relations`. -/

@[expose] public section

namespace FreeCenter.Initial

open SkewGroup FreeAction

noncomputable section

attribute [local instance] onRows onFirst onLetters onLetters_comm


variable {k C G α : Type*} [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α] (T : Tower (rho k C G α))


variable {ι : Type*}

theorem stable : StableEven T.H T.s (coeff T).toRingHom.fieldRange := by
  refine ⟨T.odd_s,K_even T,?_,?_⟩
  · have h := c_mem T
    rw [Tower.c,pow_two,Units.val_mul] at h
    exact h
  · intro a ha
    exact (show ad T.s a ∈ K T from (ad_K T) ▸
      (show ad T.s a ∈ (K T).map (ad T.s).toRingHom from ⟨a,ha,rfl⟩))

theorem scalars (a : k) : T.H.Even (algebraMap k T.Ω a) := by
  rw [← T.base.commutes]
  exact T.even_base _

abbrev emptyPiece := (stable T).cut
abbrev point := Piece.full T.H (scalars T) T.s T.odd_s

local instance : Algebra k (point T).E := (point T).algE

theorem point_arrow :
    ∃ f : (emptyPiece T).Arrow (point T), f.d = (stable T).embed :=
  Piece.Arrow.of_graded _ (stable T).embed_graded (stable T).embed_s

def baseArrow := (point_arrow T).choose

theorem baseArrow_even (x : CoeffField k C G α) :
    (point T).inc ((baseArrow T).e x) = coeff T x := by
  rw [← (baseArrow T).inc,show (baseArrow T).d = _ from (point_arrow T).choose_spec]
  rfl

theorem r_mem (j : ℤ) (v : FreeGroup α) : (r T j v : T.Ω) ∈ K T := by
  induction v using FreeGroup.induction_on with
  | one => rw [map_one, Units.val_one]; exact one_mem _
  | of e =>
    unfold r mapUnits
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    refine RingHom.mem_fieldRange.mpr ⟨_,(coeff_first T (freeVar k C (Row α) (j,e))).trans ?_⟩
    rw [rowsIncl_var]
    rfl
  | inv_of e ih => rw [map_inv,Units.val_inv_eq_inv_val]; exact inv_mem ih
  | mul u v hu hv => rw [map_mul,Units.val_mul]; exact mul_mem hu hv

theorem U_even (v : FreeGroup α) : T.H.Even (U T v) := by
  rw [U_eq,Units.val_mul]
  apply Grading.Even.mul _ T.even_c
  rw [b,Units.val_mul,Units.val_inv_eq_inv_val]
  exact (T.even_base _).mul (T.even_base _).inv

def R0 (v : FreeGroup α) : (emptyPiece T).Eˣ :=
  (umap_range_iff.mp (show (r T 0 v : T.Ω) ∈ (coeff T).toRingHom.fieldRange from r_mem T 0 v)).choose
def U0 (v : FreeGroup α) : (point T).Eˣ :=
  ((point T).unit_pull (x := U T v) (U_even T v)).choose

theorem R0_eq (v : FreeGroup α) : umap (coeff T) (R0 T v) = r T 0 v :=
  (umap_range_iff.mp (show (r T 0 v : T.Ω) ∈ (coeff T).toRingHom.fieldRange from
    r_mem T 0 v)).choose_spec

theorem U0_eq (v : FreeGroup α) : umap (point T).inc (U0 T v) = U T v :=
  ((point T).unit_pull (x := U T v) (U_even T v)).choose_spec

theorem c0_eq : umap (coeff T) (emptyPiece T).c = T.c := (stable T).embed_square

theorem c_transcendental : Transcendental k (T.c : T.Ω) :=
  IndependentPowers.transcendental (i := T.j) T.independent_c

/-- The actual data of the first row. The even field of the empty
interval is the combined fraction model of line 620, embedded by coeff. -/
def start (v : ι → FreeGroup α) (hv : Representatives G v) : Start k ι where
  M := emptyPiece T
  P := point T
  F := baseArrow T
  r j := R0 T (v j)
  U j := U0 T (v j)
  trans := (transcendental_map_iff (coeff T)).mp (by
    rw [← umap_val,c0_eq]; exact c_transcendental T)
  free := by
    rw [← freeLetters_map_iff (point T).inc]
    have he : (point T).inc.comp (baseArrow T).e = coeff T := AlgHom.ext (baseArrow_even T)
    rw [he]
    convert parameters_free T v hv using 1
    funext p
    rcases p with ⟨j,_ | _⟩
    · exact congrArg Units.val (U0_eq T (v j))
    · exact congrArg Units.val (((point T).inc_inverse (U0 T (v j))).trans
        (congrArg (MulAut.conj T.s⁻¹) (U0_eq T (v j))))

theorem start_a (v : ι → FreeGroup α) (hv : Representatives G v) (j : ι) :
    umap (coeff T) ((start T v hv).a j) = a T (v j) := by
  have he (x : (emptyPiece T).Eˣ) :
      umap (coeff T) ((emptyPiece T).reflect x) = MulAut.conj T.s (umap (coeff T) x) :=
    Units.ext ((stable T).embed_theta x)
  change umap (coeff T) (R0 T _ * ((emptyPiece T).reflect (R0 T _))⁻¹) = _
  rw [map_mul,map_inv,he,R0_eq]
  rfl

theorem start_beta (v : ι → FreeGroup α) (hv : Representatives G v) (j : ι) :
    umap (coeff T) ((start T v hv).β j) = beta T (v j) := by
  change umap (coeff T) (MulAut.conj (R0 T (v j)) (emptyPiece T).c) = _
  rw [umap_conj,R0_eq,c0_eq]
  rfl

end
end FreeCenter.Initial
