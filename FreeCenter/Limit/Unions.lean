module

public import FreeCenter.Intervals.Sequence

/-! The two centered unions of `prop:limit`(b,d). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


namespace Piece.Union

variable {k : Type v} [Field k] {P : ℕ → Piece.{u} k}
  {f : ∀ n, (P n).Arrow (P (n+1))} (C : Union P f)

theorem cover_pair (x y : C.top.E) :
    ∃ n a b, (C.atLevel n).e a = x ∧ (C.atLevel n).e b = y := by
  obtain ⟨n,h⟩ := C.finite_even ((Set.finite_singleton y).insert x)
  obtain ⟨a,ha⟩ := h (Set.mem_insert _ _)
  obtain ⟨b,hb⟩ := h (Set.mem_insert_of_mem _ rfl)
  exact ⟨_,a,b,ha,hb⟩

variable {D : Type*} [DivisionRing D] [Algebra k D]

theorem consistent (g : ∀ n, (P n).E →ₐ[k] D)
    (h : ∀ n x, g (n+1) ((f n).e x) = g n x) {n m}
    {x : (P n).E} {y : (P m).E} (he : (C.atLevel n).e x = (C.atLevel m).e y) :
    g n x = g m y := by
  have hh (i j : ℕ) (hij : i ≤ j) (a : (P i).E) (b : (P j).E)
      (e : (C.atLevel i).e a = (C.atLevel j).e b) : g i a = g j b := by
    induction j,hij using Nat.le_induction with
    | base => exact congrArg _ ((C.atLevel i).e.toRingHom.injective e)
    | succ j hj ih =>
      obtain ⟨b',hb⟩ := C.mono_even hj (show (C.atLevel i).e a ∈
        Set.range (C.atLevel i).e from ⟨a,rfl⟩)
      have eq : (f j).e b' = b := (C.atLevel (j+1)).e.toRingHom.injective
        ((C.agree_even _ _).trans (hb.trans e))
      rw [← eq, h, ih b' hb.symm]
  rcases le_total n m with hn | hm
  · exact hh _ _ hn x y he
  · exact (hh _ _ hm y x he.symm).symm

/-- Descend a compatible family of even maps. -/
theorem descend (g : ∀ n, (P n).E →ₐ[k] D)
    (h : ∀ n x, g (n+1) ((f n).e x) = g n x) :
    ∃ l : C.top.E →ₐ[k] D, ∀ n x, l ((C.atLevel n).e x) = g n x := by
  choose i a ha using C.cover_even
  let l (x : C.top.E) := g (i x) (a x)
  have he (n) (x) : l ((C.atLevel n).e x) = g n x := C.consistent g h (ha _)
  have hs : l 0 = 0 := by rw [← map_zero (C.atLevel 0).e, he, map_zero]
  have ho : l 1 = 1 := by rw [← map_one (C.atLevel 0).e, he, map_one]
  have hc (c : k) : l (algebraMap k C.top.E c) = algebraMap k D c := by
    rw [← (C.atLevel 0).e.commutes,he,(g 0).commutes]
  have hm (x y) : l (x*y) = l x * l y := by
    obtain ⟨n,a,b,rfl,rfl⟩ := C.cover_pair x y
    rw [← map_mul,he,he,he,map_mul]
  have hadd (x y) : l (x+y) = l x + l y := by
    obtain ⟨n,a,b,rfl,rfl⟩ := C.cover_pair x y
    rw [← map_add,he,he,he,map_add]
  exact ⟨{ toFun := l, map_zero' := hs, map_one' := ho, map_mul' := hm,
           map_add' := hadd, commutes' := hc },he⟩

end Piece.Union

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

/-- The unions for centers 0 and 1/2, indexed by [-n,n] and
[-n,n+1] respectively. -/
structure Limits (I : IntervalChain S) where
  even : Piece.Union (fun n => I.D (2*n)) (fun n => I.mid (2*n))
  odd : Piece.Union (fun n => I.D (2*n+1)) (fun n => I.mid (2*n+1))

namespace Limits

theorem exists_limits (I : IntervalChain S) : Nonempty (Limits I) := by
  obtain ⟨a⟩ := Piece.union_exists (fun n => I.D (2*n)) (fun n => I.mid (2*n))
  obtain ⟨b⟩ := Piece.union_exists (fun n => I.D (2*n+1)) (fun n => I.mid (2*n+1))
  exact ⟨⟨a,b⟩⟩

variable (L : Limits I)

abbrev B₀ := L.even.top
abbrev B₁ := L.odd.top
abbrev E := L.B₀.E

instance countable₀ : Countable L.B₀.E := L.even.countable (fun _ => I.countable _)
instance countable₁ : Countable L.B₁.E := L.odd.countable (fun _ => I.countable _)
instance countableD₀ : Countable L.B₀.D := L.B₀.countableD
instance countableD₁ : Countable L.B₁.D := L.B₁.countableD

theorem graded₀ : GradedEC k L.B₀.G := L.even.gradedEC 0 (fun _ _ => I.realizes _)
theorem graded₁ : GradedEC k L.B₁.G := L.odd.gradedEC 0 (fun _ _ => I.realizes _)

/-- `prop:limit`(d), for the first union and E. -/
theorem limit₀ : EC k L.E ∧ EC k L.B₀.D ∧ RingElementary L.B₀.inc.toRingHom ∧
    ∃ e : L.E ≃+* L.B₀.D, ∀ a : k, e (algebraMap k L.E a) = algebraMap k L.B₀.D a :=
  L.graded₀.limit_of_even _ L.B₀.even L.B₀.inc.commutes L.B₀.odd L.B₀.s.ne_zero

end Limits
end
end FreeCenter
