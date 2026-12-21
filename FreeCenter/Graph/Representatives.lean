module

public import FreeCenter.Graph.Shifts

/-! The precise word family of `aux:shifts`. For an edge its
stabilizer is trivial. On nonedges the designated shift fixes both
letters. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Graph


open Initial

variable (S : Set ℕ)
attribute [local instance] action

def pairWord (i j : Side) : FreeGroup (Alphabet S) :=
  (FreeGroup.of (left S i))⁻¹ * FreeGroup.of (right S j)

def readL : FreeGroup (Alphabet S) →* FreeGroup (Left S) :=
  FreeGroup.lift (Sum.elim FreeGroup.of (fun _ => 1))

def readR : FreeGroup (Alphabet S) →* FreeGroup (Right S) :=
  FreeGroup.lift (Sum.elim (fun _ => 1) (Sum.elim FreeGroup.of (fun _ => 1)))

variable (g : Lambda S) (i j : Side)

theorem read_left : readL S (moveWord g (pairWord S i j)) =
    (FreeGroup.of (⟨i,(g : Lambda S ⧸ stabilizer S (.inl i))⟩ : Left S))⁻¹ := by
  simp only [pairWord,moveWord,readL,map_mul,map_inv,FreeGroup.map.of,FreeGroup.lift_apply_of]
  change ((Sum.elim FreeGroup.of (fun _ => 1) (move S g (left S i)))⁻¹ *
    Sum.elim FreeGroup.of (fun _ => 1) (move S g (right S j))) = _
  simp [move,left,right]

theorem read_right : readR S (moveWord g (pairWord S i j)) =
    FreeGroup.of (⟨j,(g : Lambda S ⧸ stabilizer S (.inr j))⟩ : Right S) := by
  let f : Alphabet S → FreeGroup (Right S) :=
    Sum.elim (fun _ => 1) (Sum.elim FreeGroup.of (fun _ => 1))
  simp only [pairWord,moveWord,readR,map_mul,map_inv,FreeGroup.map.of,FreeGroup.lift_apply_of]
  change (f (move S g (left S i)))⁻¹ * f (move S g (right S j)) = _
  simp [f,move,left,right]

theorem pair_stabilizer : moveWord g (pairWord S i j) = pairWord S i j ↔
    g ∈ stabilizer S (.inl i) ∧ g ∈ stabilizer S (.inr j) := by
  constructor
  · intro h
    have e : moveWord g (pairWord S i j) = moveWord (1 : Lambda S) (pairWord S i j) :=
      h.trans (one_word _).symm
    have h₁ := congrArg (readL S) e
    have h₂ := congrArg (readR S) e
    rw [read_left,read_left] at h₁
    rw [read_right,read_right] at h₂
    simpa [Sigma.mk.injEq,QuotientGroup.eq_one_iff] using
      And.intro (FreeGroup.of_injective (inv_injective h₁)) (FreeGroup.of_injective h₂)
  · rintro ⟨hl,hr⟩
    rw [pairWord,moveWord,map_mul,map_inv,FreeGroup.map.of,FreeGroup.map.of,
      (left_fixed S g i).mpr hl,(right_fixed S g j).mpr hr]

theorem pair_ne : pairWord S i j ≠ 1 := by
  intro h
  have he := read_right S 1 i j
  rw [h,map_one,map_one] at he
  exact FreeGroup.of_ne_one _ he.symm

theorem distinct_pairs {i' j'} (he : moveWord g (pairWord S i j) = pairWord S i' j') :
    i = i' ∧ j = j' := by
  have h := he.trans (one_word (G := Lambda S) _).symm
  have h₁ := congrArg (readL S) h
  have h₂ := congrArg (readR S) h
  rw [read_left,read_left] at h₁
  rw [read_right,read_right] at h₂
  exact ⟨congrArg Sigma.fst (FreeGroup.of_injective (inv_injective h₁)),
    congrArg Sigma.fst (FreeGroup.of_injective h₂)⟩

open Classical in
def readOld : FreeGroup (Alphabet S) →* FreeGroup ℕ :=
  FreeGroup.lift (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1)
    (fun p => if p.2 = 1 then FreeGroup.of p.1 else 1)))

theorem old_move (v : FreeGroup ℕ) :
    readOld S (moveWord g (FreeGroup.map (old S) v)) = (by
      classical
      exact if g = 1 then v else 1) := by
  classical
  induction v using FreeGroup.induction_on with
  | one => simp
  | of t =>
    rw [FreeGroup.map.of,moveWord,FreeGroup.map.of,readOld, FreeGroup.lift_apply_of]
    change (if g*1 = 1 then FreeGroup.of t else 1) = _
    rw [mul_one]
  | inv_of t ih => rw [map_inv,map_inv,map_inv,ih]; split <;> simp
  | mul u v hu hv => rw [map_mul,map_mul,map_mul,hu,hv]; split <;> simp

theorem read_pair : readOld S (moveWord g (pairWord S i j)) = 1 := by
  simp only [moveWord,pairWord,readOld,map_mul,map_inv,FreeGroup.map.of,FreeGroup.lift_apply_of]
  change (1 : FreeGroup ℕ)⁻¹ * 1 = 1
  rw [inv_one,mul_one]

theorem no_old (v : FreeGroup ℕ) :
    readR S (moveWord g (FreeGroup.map (old S) v)) = 1 := by
  induction v using FreeGroup.induction_on with
  | one => simp
  | of t =>
    rw [FreeGroup.map.of,moveWord,FreeGroup.map.of,readR,FreeGroup.lift_apply_of]
    rfl
  | inv_of t ih => rw [map_inv,map_inv,map_inv,ih,inv_one]
  | mul u v hu hv => rw [map_mul,map_mul,map_mul,hu,hv,one_mul]

abbrev Labels := Edge S ⊕ OldWords
instance : Nonempty (Labels S) := ⟨.inr (Classical.arbitrary _)⟩

def words : Labels S → FreeGroup (Alphabet S)
  | .inl a => pairWord S a.val.1 a.val.2
  | .inr v => FreeGroup.map (old S) v.val

theorem representatives : Representatives (Lambda S) (words S) := by
  classical
  constructor
  · rintro (a | v)
    · exact pair_ne S _ _
    · exact fun h => v.prop (FreeGroup.map_injective (old_inj S) (h.trans (map_one _).symm))
  · rintro (a | v) b he
    · exact trivial_inter a.prop ((pair_stabilizer S b _ _).mp he).1
        ((pair_stabilizer S b _ _).mp he).2
    · by_contra hb
      have hh := congrArg (readOld S) (he.trans (one_word (G := Lambda S) _).symm)
      simp only [words,old_move,hb,↓reduceIte] at hh
      exact v.prop hh.symm
  · rintro (a | v) (b | w) c he
    · obtain ⟨h₁,h₂⟩ := distinct_pairs S c _ _ he
      exact congrArg Sum.inl (Subtype.ext (Prod.ext h₁ h₂))
    · have hh := congrArg (readOld S) (he.trans (one_word (G := Lambda S) _).symm)
      simp only [words,read_pair,old_move,↓reduceIte] at hh
      exact (w.prop hh.symm).elim
    · have hh := congrArg (readR S) (he.trans (one_word (G := Lambda S) _).symm)
      simp only [words,no_old,read_right] at hh
      exact (FreeGroup.of_ne_one _ hh.symm).elim
    · have hh := congrArg (readOld S) (he.trans (one_word (G := Lambda S) _).symm)
      simp only [words,old_move,↓reduceIte] at hh
      split at hh
      · exact congrArg Sum.inr (Subtype.ext hh)
      · exact (w.prop hh.symm).elim

end Graph
end
end FreeCenter
