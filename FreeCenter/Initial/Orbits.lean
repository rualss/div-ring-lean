module

public import FreeCenter.Initial.Shifts

/-! The disjoint orbits of the step-two differences in `lem:params`. -/

@[expose] public section

namespace FreeCenter.Initial

open SkewGroup FreeAction

noncomputable section

attribute [local instance] onRows onFirst onLetters onLetters_comm


section Words

variable {α G ι : Type*} [Group G] [MulAction G α]

def moveWord (g : G) : FreeGroup α →* FreeGroup α := FreeGroup.map (g • ·)

theorem one_word (v : FreeGroup α) : moveWord (1 : G) v = v := by
  simp [moveWord]

theorem mul_word (g h : G) (v : FreeGroup α) :
    moveWord (g*h) v = moveWord g (moveWord h v) := by
  simp only [moveWord, FreeGroup.map.comp, Function.comp_def, mul_smul]

/-- Exactly the conditions on 𝒱 in `con:initial`, lines 549–551. -/
structure Representatives (G : Type*) [Group G] [MulAction G α] (v : ι → FreeGroup α) : Prop where
  nontrivial : ∀ i, v i ≠ 1
  stabilizer : ∀ i (g : G), moveWord g (v i) = v i → g = 1
  separate : ∀ i j (g : G), moveWord g (v i) = v j → i = j

variable {v : ι → FreeGroup α}

theorem Representatives.distinct (h : Representatives G v) :
    Function.Injective (fun p : G × ι => moveWord p.1 (v p.2)) := by
  rintro ⟨g,i⟩ ⟨u,j⟩ (he : moveWord g (v i) = moveWord u (v j))
  have e : moveWord (u⁻¹*g) (v i) = v j := by
    rw [mul_word, he, ← mul_word, inv_mul_cancel, one_word]
  obtain rfl := h.separate i j _ e
  rw [inv_mul_eq_one.mp (h.stabilizer i _ e)]

theorem Representatives.ne_one (h : Representatives G v) (g : G) (i : ι) :
    moveWord g (v i) ≠ 1 := by
  intro he
  apply h.nontrivial i
  rw [← one_word (G := G) (v i), ← inv_mul_cancel g, mul_word, he, map_one]

def parity (b : Bool) : ℤ := if b then -1 else 0

def orbitIndex (p : Moves G × ι × Bool) : (G × ι) × ℤ :=
  ((p.1.1,p.2.1), parity p.2.2 + 2*p.1.2.toAdd)

omit [Group G] in
theorem orbit_injective : Function.Injective (orbitIndex (G := G) (ι := ι)) := by
  rintro ⟨⟨g,m⟩,i,b⟩ ⟨⟨u,n⟩,j,d⟩ he
  simp only [orbitIndex, Prod.mk.injEq] at he
  obtain ⟨⟨rfl,rfl⟩, he⟩ := he
  suffices m = n ∧ b = d by rw [this.1, this.2]
  cases b <;> cases d <;> simp only [parity, Bool.false_eq_true, ↓reduceIte] at he
  all_goals first | omega | exact ⟨Multiplicative.toAdd.injective (by omega), rfl⟩

end Words

variable {k C G α ι : Type*} [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α]

def wUnit (k C : Type*) [Field k] [DivisionRing C] [Algebra k C] (p : Row α) :
    (Both k C α)ˣ := Units.mk0 _ ((w_free k C α).distinct.2 p)

def rUnit (k C : Type*) [Field k] [DivisionRing C] [Algebra k C] (p : Row α) :
    (Both k C α)ˣ := Units.mk0 _ ((freeVar_free k C (Rows α)).distinct.2 (.inl p))

def orbit (k C : Type*) [Field k] [DivisionRing C] [Algebra k C] (v : ι → FreeGroup α)
    (p : Moves G × ι × Bool) : Both k C α :=
  wordDifference (wUnit k C) (moveWord p.1.1 (v p.2.1)) (parity p.2.2 + 2*p.1.2.toAdd)

omit [UniqueProds G] in
theorem orbit_free (v : ι → FreeGroup α) (h : Representatives G v) :
    FreeLetters (rowsIncl k C α) (orbit (G := G) k C v) :=
  (free_word_differences (w := wUnit k C) (w_free k C α)
    (fun p : G × ι => moveWord p.1 (v p.2)) h.distinct
    (fun p => h.ne_one p.1 p.2)).reindex (orbitIndex (ι := ι) (G := G)) orbit_injective

variable (T : Tower (rho k C G α))

def w (j : ℤ) := mapUnits (bothMap T) (FreeGroup.lift (fun e => wUnit k C (j,e)))
def r (j : ℤ) := mapUnits (bothMap T) (FreeGroup.lift (fun e => rUnit k C (j,e)))

theorem shifts_word (g : Moves G) (j : ℤ) (v : FreeGroup α) :
    MulAut.conj (shiftsAll T g) (w T j v) =
      w T (j + 2*g.2.toAdd) (moveWord g.1 v) := by
  induction v using FreeGroup.induction_on with
  | one => simp
  | of e =>
    unfold w moveWord
    rw [FreeGroup.map.of, mapUnits, mapUnits, MonoidHom.comp_apply, MonoidHom.comp_apply,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact Units.ext (shifts_w T g (j,e))
  | inv_of e ih => rw [map_inv, map_inv, map_inv, map_inv, ih]
  | mul u v hu hv => rw [map_mul, map_mul, map_mul, map_mul, hu, hv]

def b (v : FreeGroup α) (j : ℤ) := w T j v * (w T (j+2) v)⁻¹

theorem shifts_b (g : Moves G) (j : ℤ) (v : FreeGroup α) :
    MulAut.conj (shiftsAll T g) (b T v j) =
      b T (moveWord g.1 v) (j + 2*g.2.toAdd) := by
  rw [b, map_mul, map_inv, shifts_word, shifts_word, b, add_right_comm j]

theorem orbit_eq (v : ι → FreeGroup α) (p : Moves G × ι × Bool) :
    bothMap T (orbit k C v p) =
      (b T (moveWord p.1.1 (v p.2.1)) (parity p.2.2 + 2*p.1.2.toAdd) : T.Ω) := by
  unfold orbit wordDifference
  rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, b, Units.val_mul,
    Units.val_inv_eq_inv_val]
  rfl

theorem orbit_action (v : ι → FreeGroup α) (g : Moves G) (p : Moves G × ι × Bool) :
    bothMap T (orbit k C v (g*p.1,p.2)) = ad (shiftsAll T g) (bothMap T (orbit k C v p)) := by
  rw [orbit_eq, orbit_eq, ad_unit, shifts_b]
  simp only [Prod.fst_mul, Prod.snd_mul, mul_word, toAdd_mul, mul_add, add_assoc,
    add_comm (2*g.2.toAdd)]

end
end FreeCenter.Initial
