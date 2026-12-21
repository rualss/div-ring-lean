module

public import FreeCenter.Limit.Positions

/-! Shift equations, with their word witnesses in the specified
interval (`lem:diff` and `prop:limit`(c)). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


/-- Every positive-order inhomogeneous shift equation with nonzero
end coefficients has a nonzero solution. -/
def DifferenceClosed {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
    (σ : E ≃ₐ[k] E) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (p : Fin (m+1) → E) (q : E), p 0 * p (Fin.last m) ≠ 0 →
    ∃ g : Eˣ, ∑ j : Fin (m+1), p j * (σ ^ j.val) g = q

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I)

theorem interval_mid (i n) (x) :
    L.interval i (n+2) ((I.mid n).e x) = L.interval (i+1) n x := by
  rw [← I.compat n,L.left_face,L.right_face]

variable {n d : ℕ} (i : ℤ)

theorem position_product (hd : d ≤ n) (l h : S.P.Eˣ) (j : Fin (d+2)) :
    L.interval i (n+2) (Difference.product l h (I.W (n+2)) d j) =
      L.pt (i+j.val) l * L.pt (i+↑(n-d+1+j.val)) (S.P.θ h) := by
  rw [Difference.product,Units.val_mul,map_mul,umap_val,umap_val,Piece.reflect_val,
    L.interval_pt _ _ _ (by omega),L.interval_pt _ _ _ (by omega)]

theorem translated_product (hd : d ≤ n) (l h : S.P.Eˣ) (j : Fin (d+2)) :
    L.interval i (n+2) (Difference.product l h (I.W (n+2)) d j) =
      (L.σ ^ j.val) (L.interval i (n+2) (Difference.product l h (I.W (n+2)) d 0)) := by
  rw [L.position_product i hd,L.position_product i hd,map_mul,← zpow_natCast,
    L.shift_pt,L.shift_pt,Fin.val_zero,Nat.cast_zero,add_zero,add_zero,add_comm (j.val : ℤ) i,
    show (j.val : ℤ) + (i + ↑(n-d+1)) = i + ↑(n-d+1+j.val) by omega]

/-- `lem:diff`. The middle is [i+1,i+n+1]. The solution is an actual
unit of the larger interval. Its two factors are a word from the chosen
v at i and a reflected word from that same v at i+n+2−m. -/
theorem solve_interval (v : ι) (m : ℕ) (hm : 0 < m) (hlen : m < n+2)
    (p : Fin (m+1) → (I.D n).E) (q : (I.D n).E) (hp : p 0 * p (Fin.last m) ≠ 0) :
    ∃ g : (I.D (n+2)).Eˣ,
      (∑ j : Fin (m+1), L.interval (i+1) n (p j) *
        (L.σ ^ j.val) (L.interval i (n+2) g)) = L.interval (i+1) n q ∧
      ∃ l ∈ S.words v, ∃ h ∈ S.words v,
        umap (L.interval i (n+2)) g =
          umap (L.pt i) l * umap (L.pt (i+↑(n+2-m))) (S.P.reflect h) := by
  cases m with
  | zero => omega
  | succ d =>
    have hd : d ≤ n := by omega
    let r : Difference (I.D n).E := ⟨d,p,q,left_ne_zero_of_mul hp,right_ne_zero_of_mul hp⟩
    obtain ⟨l,hl,h,hh,he⟩ := I.solves n v ⟨r,hd⟩
    let x := Difference.product l h (I.W (n+2)) d
    refine ⟨x 0,?_,l,hl,h,hh,?_⟩
    · change ∑ j, (I.mid n).e (p j) * (x j : (I.D (n+2)).E) = (I.mid n).e q at he
      have hh' := congrArg (L.interval i (n+2)) he
      simp only [map_sum,map_mul,L.interval_mid] at hh'
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hh'
      exact congrArg (L.interval (i+1) n (p j) * ·) (L.translated_product i hd l h j).symm
    · apply Units.ext
      rw [umap_val,Units.val_mul,umap_val,umap_val,Piece.reflect_val]
      simpa only [Fin.val_zero,Nat.cast_zero,add_zero,
        show n+2-(d+1) = n-d+1 by omega] using L.position_product i hd l h 0

/-- All coefficients can be placed in the middle of a sufficiently
long centered interval. -/
theorem coefficients (m : ℕ) (p : Fin (m+1) → L.E) (q : L.E) :
    ∃ a : ℕ, m < 2*a+2 ∧ ∃ (r : Fin (m+1) → (I.D (2*a)).E) (s : (I.D (2*a)).E),
      (∀ j, L.interval (-(a : ℤ)) (2*a) (r j) = p j) ∧
      L.interval (-(a : ℤ)) (2*a) s = q := by
  obtain ⟨n,hn⟩ := L.even.finite_even ((Set.finite_range p).insert q)
  let a := max m n
  have hh : insert q (Set.range p) ⊆ Set.range (L.evenMap a) :=
    hn.trans (L.even.mono_even (le_max_right _ _))
  choose r hr using fun j => hh (Or.inr ⟨j,rfl⟩)
  obtain ⟨s,hs⟩ := hh (Set.mem_insert _ _)
  exact ⟨a,by unfold a; omega,r,s,fun j => (L.centered_even _ _).trans (hr j),
    (L.centered_even _ _).trans hs⟩

theorem solve_word (v : ι) (m : ℕ) (hm : 0 < m) (p : Fin (m+1) → L.E) (q : L.E)
    (hp : p 0 * p (Fin.last m) ≠ 0) :
    ∃ g : L.Eˣ, (∑ j : Fin (m+1), p j * (L.σ ^ j.val) g) = q ∧
      ∃ a b : ℤ, ∃ l ∈ S.words v, ∃ h ∈ S.words v,
        g = umap (L.pt a) l * umap (L.pt b) (S.P.reflect h) := by
  obtain ⟨a,ha,r,s,hr,hs⟩ := L.coefficients m p q
  have hn : r 0 * r (Fin.last m) ≠ 0 := by
    intro he
    apply hp
    rw [← hr,← hr,← map_mul,he,map_zero]
  obtain ⟨g,hg,h⟩ := L.solve_interval (-(a : ℤ)-1) v m hm ha r s hn
  rw [sub_add_cancel,hs] at hg
  refine ⟨umap _ g,?_,_,_,h⟩
  simpa only [hr,umap_val] using hg

/-- `prop:limit`(c). Valid in particular with q=0. -/
theorem difference_closed [Nonempty ι] : DifferenceClosed L.σ := by
  intro m hm p q hp
  obtain ⟨g,hg,_⟩ := L.solve_word (Classical.arbitrary ι) m hm p q hp
  exact ⟨g,hg⟩

end Limits
end
end FreeCenter
