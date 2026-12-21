module

public import FreeCenter.FreeSupport
public import FreeCenter.FreeSeparation

/-! The finite-subfamily reduction and step-two ratios used in
`lem:params` (lines 602–615). -/

@[expose] public section

namespace FreeCenter

open LetterRing

variable {k A D ι κ : Type*} [Field k] [DivisionRing A] [DivisionRing D]
  [Algebra k A] [Algebra k D]

namespace LetterRing

/-- Each polynomial uses only finitely many indices. -/
theorem finite_variables (p : LetterRing k A ι) :
    ∃ S : Set ι, S.Finite ∧
      ∀ (x y : ι → LetterRing k A ι), Set.EqOn x y S →
        eval (coeff k A ι) x p = eval (coeff k A ι) y p := by
  induction p using LetterRing.induction with
  | const a => exact ⟨∅, Set.finite_empty, by simp⟩
  | var j =>
    exact ⟨{j}, Set.finite_singleton _, fun x y h => by rw [eval_letter, eval_letter]; exact h rfl⟩
  | add p q hp hq | mul p q hp hq =>
    obtain ⟨S, hs, he⟩ := hp
    obtain ⟨T, ht, he'⟩ := hq
    refine ⟨S ∪ T, hs.union ht, fun x y h => ?_⟩
    simp only [map_add, map_mul, he _ _ (h.mono Set.subset_union_left),
      he' _ _ (h.mono Set.subset_union_right)]

theorem eval_id (p : LetterRing k A ι) : eval (coeff k A ι) (letter k A ι) p = p := by
  induction p using LetterRing.induction with
  | const a => exact eval_coeff ..
  | var j => exact eval_letter ..
  | add p q hp hq => rw [map_add, hp, hq]
  | mul p q hp hq => rw [map_mul, hp, hq]

end LetterRing

/-- Joint freeness follows from all its finite restrictions. The matrix
and its fullness are retained by a retraction onto a finite alphabet. -/
theorem FreeLetters.of_finite (i : A →ₐ[k] D) (x : ι → D)
    (h : ∀ S : Set ι, S.Finite → FreeLetters i (fun j : S => x j)) : FreeLetters i x := by
  classical
  rw [freeLetters_iff_inverts]
  intro n _ _ M hM
  choose t ht hvar using fun a b => finite_variables (M a b)
  let S := ⋃ a, ⋃ b, t a b
  have hs : S.Finite := Set.finite_iUnion fun a => Set.finite_iUnion (ht a)
  let u := eval (coeff k A ι) (fun j : S => letter k A ι j)
  let z := Function.extend (Subtype.val : S → ι) (letter k A S) (fun _ => 0)
  let v := eval (coeff k A S) z
  have he (j : S) : u (z j.val) = letter k A ι j := by
    unfold z
    rw [Subtype.val_injective.extend_apply]
    exact eval_letter ..
  have hu : u.toRingHom.comp v.toRingHom = (eval (coeff k A ι) (u ∘ z)).toRingHom := by
    rw [show v = eval _ _ from rfl, eval_comp]
    have hc : u.comp (coeff k A S) = coeff k A ι := AlgHom.ext (eval_coeff _ _)
    rw [hc]
  have hm : (M.map v).map u = M := by
    ext a b
    change (u.toRingHom.comp v.toRingHom) (M a b) = _
    rw [hu]
    refine (hvar a b _ (letter k A ι) ?_).trans (eval_id _)
    intro l hl
    exact he ⟨l, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, hl⟩⟩⟩
  have hfull : Full (M.map v) := Full.of_map u.toRingHom (by exact hm.symm ▸ hM)
  let y (l : S) := x l
  have hev : (eval i x).toRingHom.comp u.toRingHom = (eval i y).toRingHom := by
    unfold u
    rw [eval_comp]
    have hc : (eval i x).comp (coeff k A ι) = i := AlgHom.ext (eval_coeff _ _)
    have hl : eval i x ∘ (fun j : S => letter k A ι j) = y := funext (fun _ => eval_letter ..)
    rw [hc, hl]
  have hm' : M.map (eval i x).toRingHom = (M.map v).map (eval i y).toRingHom := by
    rw [← hev]
    change _ = ((M.map v).map u).map (eval i x).toRingHom
    rw [hm]
  rw [hm']
  exact (h S hs).inverts _ _ hfull

/-- It suffices to check finitely many first indices with unrestricted
second indices. -/
theorem FreeLetters.of_finite_left (i : A →ₐ[k] D) (x : ι × κ → D)
    (h : ∀ S : Set ι, S.Finite → FreeLetters i (fun j : S × κ => x (j.1, j.2))) :
    FreeLetters i x := by
  apply FreeLetters.of_finite
  intro T ht
  let e (j : T) : (Prod.fst '' T) × κ := (⟨j.val.1, j.val, j.prop, rfl⟩, j.val.2)
  have he : Function.Injective e := by
    intro a b hab
    have hf := congrArg Prod.fst hab
    have hs := congrArg Prod.snd hab
    exact Subtype.ext (Prod.ext (congrArg Subtype.val hf) hs)
  exact (h _ (ht.image Prod.fst)).reindex e he

end FreeCenter
