module

public import FreeCenter.Trans.Bridge

/-! Scheduling the two units at once. Rank is proved for every
label before the table's own number is selected. See `prop:trans`
and `aux:schedule`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : Intervals S}

namespace Limits

variable (L : Limits I.toIntervalChain)

open FreeCenter.Trans

variable {m n r s : ℕ}

variable (I)

def request (r m n : ℕ) (F : Bool → ℕ → Fin (n*2) → TermAt I r) : Table (I.D (2*r)).E where
  m := m
  n := n*2
  matrix b i j := F b (i.val+1) j
  offset b j := F b 0 j
  a _ := 1
  b j := if (idx n j).2 then 1 else (I.D (2*r)).c⁻¹
  d _ := 0

variable {I}

theorem supported_plain {X : Bool → Fin n → L.twins.A} (hs : L.Supported X m s)
    (b) (i : Fin m) (t : Fin (n*2)) : L.twins.plain b (X b) m i t ∈ L.ground s := by
  rw [Twins.plain,← Twins.subword_range]
  exact hs b t _ (List.range_sublist.mpr i.isLt)

theorem scheduled_units (X : Bool → Fin n → L.twins.A)
    (hs : L.Supported X m s) (hr : s+m < r)
    (rank : ∀ b, RowSurjective (L.twins.plain b (X b) m)) :
    ∃ P : Bool → L.twins.Rˣ, ∀ j : Fin (n*2),
      L.τ (L.twins.rows true (X true) (P true) j) =
        L.twins.rows false (X false) (P false) j *
          (if (idx n j).2 then 1 else (↑L.c⁻¹ : L.E)) := by
  choose t ht using fun b (i : Fin (m+1)) j =>
    (L.coefficient_recipe X hs hr b i.val (Nat.le_of_lt_succ i.isLt) j).1
  let F (b : Bool) (i : ℕ) (j : Fin (n*2)) := t b ⟨min i m,by omega⟩ j
  have he (b) (i : ℕ) (hi : i ≤ m) (j) (q) :
      L.realize r q (F b i j) = L.coefficient X r m b i q j := by
    unfold F
    rw [ht]
    simp only [min_eq_left hi]
  let A := request I r m n F
  have hv : Valid I.z (I.W (2*r)) A := by
    intro b
    apply L.recipe_rank (s := s) (by omega) (fun (i : Fin m) j => F b (i.val+1) j)
      _ (L.supported_plain hs b) (rank b) _ 
    intro q i j
    rw [he _ _ i.isLt]
    exact (L.coefficient_recipe X hs hr b (i.val+1) i.isLt j).2 q
  choose P hP using fun b => L.unit_expansion X r m b A.number
  have hrow (b) (j : Fin (n*2)) :
      L.readRow r A b j = L.twins.rows b (X b) (P b) j := by
    rw [hP]
    change L.realize r A.number (F b 0 j) +
      (∑ i : Fin m, prefixProd (L.outer r b A.number) (i.val+1) *
        L.realize r A.number (F b (i.val+1) j)) = _
    rw [he _ _ (Nat.zero_le _)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [he _ _ i.isLt]
  refine ⟨P,fun j => ?_⟩
  have ho := L.read_reflect r (by omega) A hv j
  rw [hrow,hrow] at ho
  have ha : L.middle r (A.a j) = 1 := map_one _
  have hb : L.middle r (A.b j) = (if (idx n j).2 then 1 else (↑L.c⁻¹ : L.E)) := by
    change L.middle r ((↑(if (idx n j).2 then 1 else (I.D (2*r)).c⁻¹)) : (I.D (2*r)).E) = _
    split
    · exact map_one _
    · exact congrArg Units.val ((map_inv (umap (L.middle r)) (I.D (2*r)).c).trans
        (congrArg Inv.inv (L.interval_c _ _)))
  rw [ho,ha,hb,one_mul,show L.middle r (A.d j) = 0 from map_zero _,add_zero]

end Limits
end
end FreeCenter
