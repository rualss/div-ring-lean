module

public import FreeCenter.Intervals.Geometry

/-! Integer indexing, common K and the reflection and translation
identities of `con:segments`, also for the bare interval construction
before any choice of a particular parameter. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w}

namespace Segments

variable {S : Start.{u,v,w} k ι} (I : Segments S)

theorem constant (n m : ℕ) (h : m ≤ n) (x : S.M.E) :
    (I.W n).pt m (S.F.e x) = (I.W n).pt 0 (S.F.e x) := by
  induction n generalizing m with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    have he (j) (hj : j ≤ n) :
        (I.W (n+1)).pt j (S.F.e x) = (I.W (n+1)).pt 0 (S.F.e x) := by
      rw [← (I.faces n).left j hj,ih _ hj, (I.faces n).left 0 (Nat.zero_le _)]
    by_cases hm : m ≤ n
    · exact he _ hm
    have hm' : m = n+1 := by omega
    rw [hm', ← (I.faces n).right n le_rfl, ih n le_rfl, (I.faces n).right 0 (Nat.zero_le _)]
    cases n with
    | zero => exact (I.fixed x).symm
    | succ n => exact he _ (by omega)

theorem shifts_fixed (n : ℕ) (x : S.M.E) :
    (I.edge n).right ((I.W n).pt 0 (S.F.e x)) =
      (I.edge n).left ((I.W n).pt 0 (S.F.e x)) := by
  rw [(I.faces n).right _ (Nat.zero_le _),(I.faces n).left _ (Nat.zero_le _)]
  exact I.constant _ _ (by omega) _

/-- Send point m of [i, i+n] into its copy of the normalized window. -/
def atPoint (i : ℤ) (n : ℕ) (m : ℤ) := (I.W n).pt (m-i).toNat

theorem reflection {i j m : ℤ} (hi : i ≤ m) (hj : m ≤ j) (p : S.P.E) :
    (I.D (j-i).toNat).θ (I.atPoint i (j-i).toNat m p) =
      I.atPoint i (j-i).toNat (i+j-m) (S.P.θ p) := by
  rw [atPoint,atPoint,(I.W _).reflpt _ (by omega),show
    (j-i).toNat - (m-i).toNat = (i+j-m-i).toNat by omega]

theorem translation {i j m : ℤ} (hi : i ≤ m) (hj : m ≤ j) (p : S.P.E) :
    let n := (j-i).toNat
    (I.D (n+1)).θ ((I.edge n).left ((I.D n).θ.symm (I.atPoint i n m p))) =
      I.atPoint i (n+1) (m+1) p := by
  intro n
  change (I.edge n).right ((I.W n).pt (m-i).toNat p) = _
  rw [(I.faces n).right _ (by dsimp [n]; omega),atPoint,
    show (m+1-i).toNat = (m-i).toNat + 1 by omega]

theorem generates (n : ℕ) :
    generated k (Set.range (I.edge n).left ∪ Set.range ((I.D (n+1)).θ ∘ (I.edge n).left)) = ⊤ :=
  (I.gen n).reflected

end Segments

namespace Initial

open SkewGroup FreeAction

attribute [local instance] onRows onFirst onLetters onLetters_comm

/-- Geometry including all the point copies for every allowed
parameter set, including the empty set. -/
theorem segments (k : Type v) (C : Type u) (G : Type z) {α : Type w} [Field k]
    [DivisionRing C] [Algebra k C] [CommGroup G] [Module.Free ℤ (Additive G)] [MulAction G α]
    [Countable C] [Countable G] [Countable α] (V : Set (FreeGroup α))
    (hv : Representatives G (fun j : V => j.val)) :
    let _ := uniqueProds_of_free G
    Nonempty (Segments (start (initialTower k C G α) (fun j : V => j.val) hv)) := by
  let _ := uniqueProds_of_free G
  let T := initialTower k C G α
  have : Countable (start T _ hv).P.E := point_countable T
  exact Start.segments.{max u z,v,w} (start T _ hv)

end Initial
end
end FreeCenter
