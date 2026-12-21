module

public import FreeCenter.Trans.Expansion

/-! Read back the simultaneous table at the centered interval of
length 2r+2, with the original table number and endpoint letters.
See `aux:schedule`, `prop:trans`. -/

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

theorem done_stage {n : ℕ} (hn : 0 < n) :
    Done I.z (I.W n) (I.W (n+1)) (I.edge n) (I.edge (n+1)) (I.mid n) := by
  cases n with
  | zero => omega
  | succ n => exact I.done n

variable {I}

theorem middle_face (r : ℕ) (x : (I.D (2*r)).E) :
    L.interval (-(↑(r+1) : ℤ)) (2*r+2) ((I.mid (2*r)).e x) = L.middle r x := by
  rw [← I.compat,left_face,right_face,show -(↑(r+1) : ℤ)+1 = -↑r by omega]

theorem middle_right (r : ℕ) (x : (I.D (2*r)).E) :
    L.interval (-(↑(r+1) : ℤ)) (2*r+1) ((I.edge (2*r)).right x) = L.middle r x := by
  rw [right_face,show -(↑(r+1) : ℤ)+1 = -↑r by omega]

def readRow (r : ℕ) (t : Table (I.D (2*r)).E) (b : Bool) (j : Fin t.n) : L.E :=
  L.realize r t.number (t.offset b j) +
    ∑ i : Fin t.m, prefixProd (L.outer r b t.number) (i.val+1) *
      L.realize r t.number (t.matrix b i j)

theorem read_output (r : ℕ) (t : Table (I.D (2*r)).E) (b : Bool) (j : Fin t.n) :
    L.interval (-(↑(r+1) : ℤ)) (2*r+1)
      (output I.z (I.W (2*r)) (I.W (2*r+1)) (I.edge (2*r)) t b j) = L.readRow r t b j := by
  have he : L.interval (-(↑(r+1) : ℤ)) (2*r+1) ∘ letter I.z (I.W (2*r+1)) t b =
      L.outer r b t.number := by
    funext j
    rw [Function.comp_apply,letter,L.interval_pt _ _ _ (by omega),Nat.cast_zero,add_zero]
    rfl
  simp only [output,map_add,L.middle_right,map_sum,map_mul,map_prefixProd,he]
  rfl

theorem read_reflect (r : ℕ) (hr : 0 < r) (t : Table (I.D (2*r)).E)
    (ht : Valid I.z (I.W (2*r)) t) (j : Fin t.n) :
    L.τ (L.readRow r t true j) =
      L.middle r (t.a j)*L.readRow r t false j*L.middle r (t.b j) + L.middle r (t.d j) := by
  have he := congrArg (L.interval (-(↑(r+1) : ℤ)) (2*r+2))
    (done_stage I (n := 2*r) (by omega) t ht j)
  rw [L.reflect,show -(↑(r+1) : ℤ) + (-(↑(r+1) : ℤ) + ↑(2*r+2)) = 0 by omega,
    zpow_zero,AlgEquiv.one_apply,L.left_face,L.read_output,map_add,map_mul,map_mul,
    L.left_face,L.read_output,L.middle_face,L.middle_face,L.middle_face] at he
  exact he

end Limits
end
end FreeCenter
