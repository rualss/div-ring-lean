module

public import FreeCenter.GradedFraction

/-! Generating compatible gradings for `base:cohn` and `lem:grading`.
The two types of homogeneous elements are detected by the two forms
of an upper triangular matrix, including in characteristic two. -/

@[expose] public section

namespace FreeCenter.Grading

abbrev Block (R : Type*) := Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R

variable {R S : Type*} [Ring R] [Ring S]

/-- The upper triangular encoding of a grading on a subring. -/
def encode (G : Grading S) (i : S →+* R) : S →+* Block R where
  toFun x := tri (i (G.sign x)) (i (G.proj x)) (i x)
  map_zero' := by simp only [map_zero, tri_zero]
  map_one' := by simp only [map_one, G.one, map_zero, tri_one]
  map_add' x y := by simp only [map_add, tri_add]
  map_mul' x y := by simp only [map_mul, G.mul_sign, map_add, tri_mul]

theorem encode_apply (G : Grading S) (i : S →+* R) (x : S) :
    G.encode i x = tri (i (G.sign x)) (i (G.proj x)) (i x) := rfl

variable (F : R →+* Block R)

def IsEven (x : R) : Prop := F x = tri x 0 x
def IsOdd (x : R) : Prop := F x = tri (-x) x x

/-- Decomposition into two elements with the prescribed matrix forms. -/
def Splits (x : R) : Prop := ∃ a b, x = a+b ∧ IsEven F a ∧ IsOdd F b

variable {F} {x y : R}

theorem IsEven.add (hx : IsEven F x) (hy : IsEven F y) : IsEven F (x+y) := by
  rw [IsEven, map_add, hx, hy, tri_add, zero_add]

theorem IsOdd.add (hx : IsOdd F x) (hy : IsOdd F y) : IsOdd F (x+y) := by
  rw [IsOdd, map_add, hx, hy, tri_add, neg_add]

theorem IsEven.mul (hx : IsEven F x) (hy : IsEven F y) : IsEven F (x*y) := by
  rw [IsEven, map_mul, hx, hy, tri_mul, mul_zero, zero_mul, zero_add]

theorem IsOdd.mul (hx : IsOdd F x) (hy : IsOdd F y) : IsEven F (x*y) := by
  rw [IsEven, map_mul, hx, hy, tri_mul, neg_mul_neg, neg_mul, neg_add_cancel]

theorem IsEven.mul_odd (hx : IsEven F x) (hy : IsOdd F y) : IsOdd F (x*y) := by
  rw [IsOdd, map_mul, hx, hy, tri_mul, mul_neg, zero_mul, add_zero]

theorem IsOdd.mul_even (hx : IsOdd F x) (hy : IsEven F y) : IsOdd F (x*y) := by
  rw [IsOdd, map_mul, hx, hy, tri_mul, neg_mul, mul_zero, zero_add]

theorem IsEven.splits (hx : IsEven F x) : Splits F x :=
  ⟨x, 0, (add_zero _).symm, hx, by rw [IsOdd, map_zero, neg_zero, tri_zero]⟩

theorem IsOdd.splits (hx : IsOdd F x) : Splits F x :=
  ⟨0, x, (zero_add _).symm, by rw [IsEven, map_zero, tri_zero], hx⟩

theorem Splits.add (hx : Splits F x) (hy : Splits F y) : Splits F (x+y) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hx
  obtain ⟨c, d, rfl, hc, hd⟩ := hy
  exact ⟨_, _, add_add_add_comm .., ha.add hc, hb.add hd⟩

theorem Splits.mul (hx : Splits F x) (hy : Splits F y) : Splits F (x*y) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hx
  obtain ⟨c, d, rfl, hc, hd⟩ := hy
  refine ⟨_, _, ?_, (ha.mul hc).add (hb.mul hd), (ha.mul_odd hd).add (hb.mul_even hc)⟩
  rw [add_mul, mul_add, mul_add]
  abel

theorem splits_of_encode (G : Grading S) (i : S →+* R)
    (he : ∀ a, F (i a) = G.encode i a) (a : S) : Splits F (i a) := by
  refine ⟨i (a - G.proj a), i (G.proj a), by rw [map_sub, sub_add_cancel], ?_, ?_⟩
  · rw [IsEven, he, encode_apply, sign_apply, show G.proj (a - G.proj a) = 0 from G.even_part a,
      sub_zero, sub_zero, map_zero]
  · rw [IsOdd, he, encode_apply, sign_apply, G.idem, sub_self, zero_sub, map_neg]

variable (F)

def read : R →+ R := AddMonoidHom.mk' (fun x => F x (Sum.inl ()) (Sum.inr ()))
  (by intro a b; rw [map_add]; rfl)

theorem read_tri {x a b c : R} (h : F x = tri a b c) : read F x = b :=
  congrArg (fun M : Block R => M (Sum.inl ()) (Sum.inr ())) h

theorem read_parts {x : R} (h : Splits F x) :
    IsEven F (x - read F x) ∧ IsOdd F (read F x) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  rw [map_add, read_tri F ha, read_tri F hb, zero_add, add_sub_cancel_right]
  exact ⟨ha, hb⟩

/-- Once every generator splits and the generators exhaust R under
addition and multiplication, the top-right entry defines a grading. -/
def ofSplits (hs : ∀ x, Splits F x) : Grading R where
  proj := read F
  one := read_tri F ((map_one F).trans tri_one.symm)
  idem x := read_tri F (read_parts F (hs x)).2
  mul x y := by
    obtain ⟨a, b, rfl, ha, hb⟩ := hs x
    obtain ⟨c, d, rfl, hc, hd⟩ := hs y
    rw [add_mul, mul_add, mul_add, map_add, map_add, map_add,
      read_tri F (ha.mul hc), read_tri F (ha.mul_odd hd), read_tri F (hb.mul_even hc),
      read_tri F (hb.mul hd), map_add, map_add, read_tri F ha, read_tri F hb, read_tri F hc,
      read_tri F hd, zero_add, zero_add, zero_add, add_zero, add_sub_cancel_right,
      add_sub_cancel_right]

theorem preserves_of_encode (hs : ∀ x, Splits F x) (G : Grading S) (i : S →+* R)
    (he : ∀ a, F (i a) = G.encode i a) : G.Preserves (ofSplits F hs) i :=
  fun x => read_tri F ((he x).trans (encode_apply G i x))

theorem Preserves.comp {D : Type*} [Ring D] {G : Grading S} {H : Grading R}
    {J : Grading D} {i : S →+* R} {j : R →+* D}
    (hi : G.Preserves H i) (hj : H.Preserves J j) : G.Preserves J (j.comp i) := by
  intro x
  rw [RingHom.comp_apply, hj, hi, RingHom.comp_apply]

end FreeCenter.Grading
