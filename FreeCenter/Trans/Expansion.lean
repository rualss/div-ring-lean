module

public import FreeCenter.Trans.Coefficients

/-! The exact affine prefix expansion for the two units of
`prop:trans`, lines 1406–1423. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : Intervals S}

namespace Limits

variable (L : Limits I.toIntervalChain)

open FreeCenter.Trans

variable {m n r s : ℕ}

variable (X : Bool → Fin n → L.twins.A) (r m : ℕ) (b : Bool) (q : ℕ)

def outer (j : ℕ) := L.pt (-(↑(r+1) : ℤ)) (letters I r q b j)

def front (i : ℕ) (t : Fin (n*2)) :=
  L.remaining X r b (List.range i) i (m-i) q t

theorem front_succ (i : ℕ) (hi : i < m) (t : Fin (n*2)) :
    L.front X r m b q i t =
      L.coefficient X r m b i q t + L.outer r b q i * L.front X r m b q (i+1) t := by
  unfold front coefficient
  rw [show m-i = m-(i+1)+1 by omega,remaining_succ,List.range_succ]
  simp [moved,walk_exact,pos,outer]

theorem front_end (t : Fin (n*2)) :
    L.front X r m b q m t = L.coefficient X r m b m q t := by
  simp [front,coefficient,remaining]

theorem expand_to (i : ℕ) (hi : i ≤ m) (t : Fin (n*2)) :
    L.front X r m b q 0 t =
    (∑ j ∈ Finset.range i, prefixProd (L.outer r b q) j * L.coefficient X r m b j q t) +
      prefixProd (L.outer r b q) i * L.front X r m b q i t := by
  induction i with
  | zero => simp [prefixProd]
  | succ i ih =>
    rw [ih (by omega),L.front_succ X r m b q i hi t,Finset.sum_range_succ,prefixProd,
      mul_add,mul_assoc,add_assoc]

theorem expansion_rows (t : Fin (n*2)) :
    L.twins.rows b (X b) (L.factorsAt r q b (List.range m)) t =
      L.coefficient X r m b 0 q t + ∑ i : Fin m,
        prefixProd (L.outer r b q) (i.val+1) * L.coefficient X r m b (i.val+1) q t := by
  have he := L.expand_to X r m b q m le_rfl t
  rw [front_end,← Finset.sum_range_succ,Finset.sum_range_succ',prefixProd,one_mul,
    Finset.sum_range,add_comm] at he
  simpa only [front,remaining,List.range_zero,Nat.sub_zero,← List.range_eq_range',
    Twins.subword,List.map_nil,List.prod_nil,Units.val_one,one_mul] using he

theorem unit_expansion :
    ∃ P : L.twins.Rˣ, ∀ t : Fin (n*2),
      L.twins.rows b (X b) P t =
        L.coefficient X r m b 0 q t + ∑ i : Fin m,
          prefixProd (L.outer r b q) (i.val+1) * L.coefficient X r m b (i.val+1) q t := by
  have hu : IsUnit (L.factorsAt r q b (List.range m)) := L.twins.factors_unit _ _
  exact ⟨hu.unit,L.expansion_rows X r m b q⟩

end Limits
end
end FreeCenter
