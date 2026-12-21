module

public import FreeCenter.Trans.Positions
public import FreeCenter.Trans.Rank

/-! The two endpoint reserves for Step 2 of `prop:trans`.
The right reserve in the construction is reflected, so its
unreflected half requires conjugation by c⁻¹. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Trans


abbrev Bundle := (ℕ × Bool × ℕ) × Bool

def slot (n : ℕ) (p : Bundle) : PairIndex := ((n,p.1),p.2)

theorem slot_inj (n) : Function.Injective (slot n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [slot] using h

def other (p : Bundle) : Bundle := (p.1,!p.2)
theorem other_inj : Function.Injective other :=
  (show Function.LeftInverse other other from fun p => by simp [other]).injective

end Trans

namespace Limits

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : Intervals S}
    (L : Limits I.toIntervalChain)

open FreeCenter.Trans

def fresh (N : ℕ) (i : ℤ) (p : Bundle) : L.E :=
  L.pt i (pair (X := S.P) I.z N (slot 0 p))

theorem c_point (i : ℤ) : umap (L.pt i) S.P.c = L.c := by
  rw [pt,umap_comp,L.atZero.square]
  exact Units.ext (L.shift_fixed L.sigma_c _)

theorem c_band (i : ℤ) (n) : (L.c : L.E) ∈ L.band i n :=
  RingHom.mem_fieldRange.mpr ⟨_,congrArg Units.val (L.interval_c i n)⟩

theorem fresh_eq {n N : ℕ} (h : n ≤ N) (i : ℤ) (p : Bundle) :
    L.fresh N i p = L.pt i (pair (X := S.P) I.z n (slot (N-n) p)) := by
  simp only [fresh,pair,slot,Nat.add_zero,Nat.add_sub_of_le h]
  rfl

theorem fresh_left (i : ℤ) {n N : ℕ} (h : n ≤ N) :
    FreeLetters (L.interval (i+1) n) (L.fresh N i) := by
  convert (L.left_reserve i n).reindex _ (slot_inj (N-n)) using 1
  exact funext (L.fresh_eq h i)

theorem right_reserve (i : ℤ) (n : ℕ) :
    FreeLetters (L.interval i n) (fun p =>
      L.pt (i+(n+1 : ℕ)) (S.P.θ (pair (X := S.P) I.z n p))) := by
  have h := (freeLetters_map_iff (L.interval i (n+1)) _ _).mpr (I.back n)
  have he : (L.interval i (n+1)).comp (I.edge n).left = L.interval i n :=
    AlgHom.ext (L.left_face _ _)
  rw [he] at h
  convert h using 1
  funext p
  simp only [Function.comp_apply,(I.W (n+1)).reflpt 0 (Nat.zero_le _),Nat.sub_zero,
    L.interval_pt _ _ _ le_rfl]

theorem fresh_right (i : ℤ) {n N : ℕ} (h : n ≤ N) :
    FreeLetters (L.interval i n) (L.fresh N (i+(n+1 : ℕ))) := by
  let a := fun p : Bundle => if p.2 then (1 : L.Eˣ) else L.c⁻¹
  have ha (p : Bundle) : (a p : L.E) ∈ L.band i n := by
    unfold a
    split
    · exact one_mem _
    rw [Units.val_inv_eq_inv_val]
    exact inv_mem (L.c_band _ _)
  have hb (p : Bundle) : (↑(a p)⁻¹ : L.E) ∈ L.band i n := by
    rw [Units.val_inv_eq_inv_val]
    exact inv_mem (ha _)
  have hf := ((L.right_reserve i n).reindex _ (slot_inj (N-n))).reindex _ other_inj
  convert hf.scales a (fun p => (a p)⁻¹) ha hb using 1
  funext p
  rw [L.fresh_eq h]
  rcases p with ⟨p,b⟩
  cases b
  · simp only [Function.comp_apply,other,slot,pair,Bool.not_false,ite_true,Piece.reflect_val,
      a,Bool.false_eq_true,ite_false,S.P.theta_sq,ad_apply,map_mul,
      show ∀ j, L.pt j S.P.c = (L.c : L.E) from fun j => congrArg Units.val (L.c_point j),
      Units.val_inv_eq_inv_val,map_inv₀,inv_inv]
    simp [mul_assoc]
  · simp [Function.comp_def,other,slot,pair,a,Piece.reflect_val]

end Limits
end
end FreeCenter
