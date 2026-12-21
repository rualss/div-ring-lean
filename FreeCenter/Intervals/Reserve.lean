module

public import FreeCenter.Intervals.Split
public import FreeCenter.Reflection

/-! A countable supply of words in each reserve letter and c,
used in `lem:relations`, `lem:diff`, and `aux:schedule`. -/

@[expose] public section

namespace FreeCenter

/-- The successive X² branches from line 683. -/
def stock {G : Type*} [Monoid G] (x : G) : ℕ → G
  | 0 => x
  | n+1 => stock x n ^ 2

/-- The XcX branches. All are positive words in x and c. -/
def reserve {G : Type*} [Monoid G] (x c : G) (n : ℕ) := stock x n * c * stock x n

theorem map_stock {G H : Type*} [Monoid G] [Monoid H] {F : Type*} [FunLike F G H]
    [MonoidHomClass F G H] (f : F) (x : G) (n : ℕ) :
    f (stock x n) = stock (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stock, map_pow, ih, stock]

theorem map_reserve {G H : Type*} [Monoid G] [Monoid H] {F : Type*} [FunLike F G H]
    [MonoidHomClass F G H] (f : F) (x c : G) (n : ℕ) :
    f (reserve x c n) = reserve (f x) (f c) n := by
  simp only [reserve, map_mul, map_stock]

theorem reserve_mem {G : Type*} [Monoid G] {S : Type*} [SetLike S G] [MulMemClass S G]
    {s : S} {x c : G} (hx : x ∈ s) (hc : c ∈ s) (n : ℕ) : reserve x c n ∈ s := by
  have he : stock x n ∈ s := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [stock, pow_two]; exact mul_mem ih ih
  exact mul_mem (mul_mem he hc) he

variable {k A D ι : Type*} [Field k] [DivisionRing A] [DivisionRing D]
  [Algebra k A] [Algebra k D]

namespace FreeLetters

variable {i : A →ₐ[k] D} {x : ι → D} {c : D}

theorem finite_reserve (h : FreeLetters i x) (hc : c ∈ i.toRingHom.fieldRange)
    (ht : Transcendental k c) (n : ℕ) :
    FreeLetters i (Sum.elim (fun l => stock (x l) n)
      (fun p : ι × Fin n => reserve (x p.1) c p.2)) := by
  induction n with
  | zero =>
    let e : ι ⊕ ι × Fin 0 → ι := Sum.elim id fun p => Fin.elim0 p.2
    have he : Function.Injective e := by
      rintro (a | a) (b | b) hab
      · exact congrArg Sum.inl hab
      · exact Fin.elim0 b.2
      · exact Fin.elim0 a.2
      · exact Fin.elim0 a.2
    convert h.reindex e he using 1
    funext p
    rcases p with p | p
    · rfl
    · exact Fin.elim0 p.2
  | succ n ih =>
    let e : ι ⊕ ι × Fin (n+1) → (ι × Bool) ⊕ ι × Fin n
      | .inl a => .inl (a,false)
      | .inr (a,l) => if h : l.val < n then .inr (a,⟨l,h⟩) else .inl (a,true)
    let r : (ι × Bool) ⊕ ι × Fin n → ι ⊕ ι × Fin (n+1)
      | .inl (a,false) => .inl a
      | .inl (a,true) => .inr (a, Fin.last n)
      | .inr (a,l) => .inr (a,l.castSucc)
    have he : Function.LeftInverse r e := by
      rintro (a | ⟨a,l⟩)
      · rfl
      · simp only [e]
        split
        · rfl
        · exact congrArg (fun j => Sum.inr (a,j)) (Fin.ext (by simp; omega))
    have hh := ih.split_left (fun _ => c) (fun _ => hc) (fun _ => ht)
    convert hh.reindex e he.injective using 1
    funext p
    rcases p with a | ⟨a,l⟩
    · rfl
    · simp only [Function.comp_apply, e, Sum.elim_inr]
      split
      · rfl
      · have hl : l.val = n := by omega
        rw [hl]
        rfl

/-- Arbitrarily many words from each endpoint, with one common
coefficient field. No finite bound on the number of rows is required. -/
theorem reserves (h : FreeLetters i x) (hc : c ∈ i.toRingHom.fieldRange)
    (ht : Transcendental k c) :
    FreeLetters i (fun p : ι × ℕ => reserve (x p.1) c p.2) := by
  classical
  apply FreeLetters.of_finite
  intro S hs
  obtain ⟨n,hn⟩ := (hs.image Prod.snd).bddAbove
  let e (p : S) : ι × Fin (n+1) :=
    (p.val.1, ⟨p.val.2, Nat.lt_succ_of_le (hn ⟨_,p.prop,rfl⟩)⟩)
  have he : Function.Injective e := by
    intro p q hp
    exact Subtype.ext (Prod.ext (congrArg (@Prod.fst ι (Fin (n+1))) hp)
      (congrArg (fun r : ι × Fin (n+1) => r.2.val) hp))
  exact (h.finite_reserve hc ht (n+1)).swap.left_of_sum.reindex e he

theorem unit_reserves {x : ι → Dˣ} (h : FreeLetters i (fun l => (x l : D))) {c : Dˣ}
    (hc : (c : D) ∈ i.toRingHom.fieldRange) (ht : Transcendental k (c : D)) :
    FreeLetters i (fun p : ι × ℕ => (↑(reserve (x p.1) c p.2) : D)) := by
  convert h.reserves hc ht using 1
  funext p
  exact map_reserve (Units.coeHom D) _ _ _

end FreeLetters
end FreeCenter
