module

public import FreeCenter.LinearRepresentation

/-! The full-matrix extension criterion (`rem:full`). The sufficiency
argument applies to nontrivial stably finite rings. This includes all
division rings and all square matrix rings over them. -/

@[expose] public section

namespace FreeCenter

variable {R S D : Type*} [Ring R] [Ring S] [DivisionRing D]

/-- Simultaneous realizability by one linear representation before and
after a substitution. -/
def Linked (i : R →+* D) (j : R →+* S) (x : D) (y : S) : Prop :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n)
    (A : Matrix n n R) (p : Matrix Unit n R) (q : Matrix n Unit R),
    Outputs i A p q x ∧ Outputs j A p q y

variable {i : R →+* D} {j : R →+* S} {x x' : D} {y y' : S}

namespace Linked

theorem scalar (i : R →+* D) (j : R →+* S) (a : R) : Linked i j (i a) (j a) :=
  ⟨Unit, inferInstance, inferInstance, _, _, _, Outputs.scalar _ _, Outputs.scalar _ _⟩

theorem zero (i : R →+* D) (j : R →+* S) : Linked i j 0 0 := by
  simpa only [map_zero] using scalar i j 0

theorem one (i : R →+* D) (j : R →+* S) : Linked i j 1 1 := by
  simpa only [map_one] using scalar i j 1

theorem neg (h : Linked i j x y) : Linked i j (-x) (-y) := by
  obtain ⟨n, _, _, _, _, _, a, b⟩ := h
  exact ⟨n, inferInstance, inferInstance, _, _, _, a.neg, b.neg⟩

theorem add (h : Linked i j x y) (h' : Linked i j x' y') : Linked i j (x + x') (y + y') := by
  obtain ⟨n, _, _, _, _, _, a, b⟩ := h
  obtain ⟨m, _, _, _, _, _, c, d⟩ := h'
  exact ⟨n ⊕ m, inferInstance, inferInstance, _, _, _, a.add c, b.add d⟩

theorem mul (h : Linked i j x y) (h' : Linked i j x' y') : Linked i j (x * x') (y * y') := by
  obtain ⟨n, _, _, _, _, _, a, b⟩ := h
  obtain ⟨m, _, _, _, _, _, c, d⟩ := h'
  exact ⟨n ⊕ m, inferInstance, inferInstance, _, _, _, a.mul c, b.mul d⟩

/-- An invertible output in the division ring makes the bordered matrix
full. Thus a legitimate substitution also gives an invertible output. -/
theorem unit (h : Linked i j x y) (hj : InvertsFull j) (hx : x ≠ 0) : IsUnit y := by
  obtain ⟨n, _, _, A, p, q, a, b⟩ := h
  exact b.border.mp (hj _ _ (Full.of_unit_map i (a.border.mpr (isUnit_iff_ne_zero.mpr hx))))

variable [IsStablyFiniteRing S]

theorem inv (h : Linked i j x y) (hx : x ≠ 0) (hy : y * y' = 1) :
    Linked i j x⁻¹ y' := by
  obtain ⟨n, _, _, A, p, q, a, b⟩ := h
  exact ⟨n ⊕ Unit, inferInstance, inferInstance, _, _, _,
    a.inv (mul_inv_cancel₀ hx), b.inv hy⟩

variable [Nontrivial S]

/-- A zero output makes the bordered matrix non-full by the fraction
hypothesis. This forces the second output to vanish, even when it could
a priori be a nonzero nonunit. -/
theorem eq_zero (h : Linked i j 0 y) (hi : FullFraction i) : y = 0 := by
  obtain ⟨n, _, _, A, p, q, a, b⟩ := h
  apply b.eq_zero
  rw [← hi.isUnit_iff, a.border]
  exact not_isUnit_zero

theorem unique (h : Linked i j x y) (h' : Linked i j x y') (hi : FullFraction i) : y = y' := by
  have he := h.add h'.neg
  rw [add_neg_cancel] at he
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact he.eq_zero hi)

end Linked

variable [IsStablyFiniteRing S]

/-- Every element of the generated division ring admits a simultaneous
linear representation after a full-matrix-inverting substitution. -/
theorem FullFraction.exists_linked (hi : FullFraction i) (hj : InvertsFull j) (x : D) :
    ∃ y : S, Linked i j x y := by
  have hx : x ∈ Subfield.closure (Set.range i) := by rw [hi.generates]; exact Subfield.mem_top _
  induction hx using Subfield.closure_induction with
  | mem a ha =>
    obtain ⟨b, rfl⟩ := ha
    exact ⟨_, Linked.scalar i j b⟩
  | one => exact ⟨1, Linked.one i j⟩
  | neg a _ ha =>
    obtain ⟨y, hy⟩ := ha
    exact ⟨_, hy.neg⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy⟩ := ha
    obtain ⟨z, hz⟩ := hb
    exact ⟨_, hy.add hz⟩
  | mul a b _ _ ha hb =>
    obtain ⟨y, hy⟩ := ha
    obtain ⟨z, hz⟩ := hb
    exact ⟨_, hy.mul hz⟩
  | inv a _ ha =>
    by_cases hn : a = 0
    · rw [hn, inv_zero]
      exact ⟨_, Linked.zero i j⟩
    obtain ⟨y, hy⟩ := ha
    have hu := hy.unit hj hn
    exact ⟨↑hu.unit⁻¹, hy.inv hn hu.unit.mul_inv⟩

/-- Two homomorphisms out of the division ring agreeing on the original
ring agree everywhere. -/
theorem FullFraction.hom_ext (hi : FullFraction i) {T : Type*} [Semiring T]
    {f g : D →+* T} (h : f.comp i = g.comp i) : f = g := by
  apply RingHom.eq_of_eqOn_of_field_closure_eq_top hi.generates
  rintro _ ⟨a, rfl⟩
  exact DFunLike.congr_fun h a

variable [Nontrivial S]

/-- The extension criterion of `rem:full`, lines 287–288. Necessity and
sufficiency, with uniqueness, in particular for any division ring S. -/
theorem FullFraction.extension_iff (hi : FullFraction i) (j : R →+* S) :
    (∃! f : D →+* S, f.comp i = j) ↔ InvertsFull j := by
  constructor
  · rintro ⟨f, hf, _⟩
    exact hi.inverts_of_extension f hf
  intro hj
  choose F hF using hi.exists_linked hj
  let f : D →+* S :=
    { toFun := F
      map_one' := (hF _).unique (Linked.one _ _) hi
      map_zero' := (hF _).unique (Linked.zero _ _) hi
      map_add' := fun a b => (hF _).unique ((hF a).add (hF b)) hi
      map_mul' := fun a b => (hF _).unique ((hF a).mul (hF b)) hi }
  have hf : f.comp i = j := RingHom.ext fun a => (hF _).unique (Linked.scalar i j a) hi
  exact ⟨f, hf, fun _ hg => hi.hom_ext (hg.trans hf.symm)⟩

/-- The division-ring version in the exact existence form of `rem:full`. -/
theorem FullFraction.exists_extension_iff (hi : FullFraction i)
    {K : Type*} [DivisionRing K] (j : R →+* K) :
    (∃ f : D →+* K, f.comp i = j) ↔ InvertsFull j := by
  exact ⟨fun ⟨f, hf⟩ => hi.inverts_of_extension f hf,
    fun h => ((hi.extension_iff _).mpr h).exists⟩

/-- Two such fraction constructions are canonically isomorphic over R. -/
theorem FullFraction.unique (hi : FullFraction i) {K : Type*} [DivisionRing K]
    {j : R →+* K} (hj : FullFraction j) : ∃! e : D ≃+* K, e.toRingHom.comp i = j := by
  obtain ⟨f, hf⟩ := (hi.exists_extension_iff j).mpr hj.inverts
  obtain ⟨g, hg⟩ := (hj.exists_extension_iff i).mpr hi.inverts
  have h₁ : f.comp g = RingHom.id K := hj.hom_ext (by rw [RingHom.comp_assoc, hg, hf, RingHom.id_comp])
  have h₂ : g.comp f = RingHom.id D := hi.hom_ext (by rw [RingHom.comp_assoc, hf, hg, RingHom.id_comp])
  refine ⟨RingEquiv.ofRingHom f g h₁ h₂, hf, fun e he => ?_⟩
  exact RingEquiv.ext fun a => DFunLike.congr_fun (hi.hom_ext (he.trans hf.symm)) a

/-- A nonzero scalar is a full one by one matrix over any ring. -/
theorem Full.scalar {a : R} (ha : a ≠ 0) : Full (cell a) := by
  intro m _ B C h
  rw [Fintype.card_unit]
  by_contra hn
  have hm : Fintype.card m = 0 := by omega
  have : IsEmpty m := Fintype.card_eq_zero_iff.mp hm
  have he := congrArg (fun M : Matrix Unit Unit R => M () ()) h
  change (B * C) () () = a at he
  rw [Matrix.mul_apply, Fintype.sum_empty] at he
  exact ha he.symm

/-- Faithfulness is already forced by inversion of full matrices. -/
theorem InvertsFull.injective (h : InvertsFull i) : Function.Injective i := by
  intro a b he
  by_contra hn
  have hu : IsUnit (cell (i (a - b))) := h Unit _ (Full.scalar (sub_ne_zero.mpr hn))
  rw [map_sub, he, sub_self, map_zero] at hu
  exact not_isUnit_zero hu

/-- Invertibility of a square matrix over a division subring is reflected
by any division ring embedding. -/
theorem unit_map_iff {K : Type*} [DivisionRing K] (f : D →+* K)
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n D) :
    IsUnit (A.map f) ↔ IsUnit A := by
  refine ⟨fun h => unit_of_injective_rows ?_, fun h => h.map f.mapMatrix⟩
  intro v w hvw
  have hw : f ∘ v = f ∘ w := by
    apply Matrix.vecMul_injective_of_isUnit h
    funext a
    dsimp only
    rw [← f.map_vecMul, ← f.map_vecMul]
    exact congrArg f (congrFun hvw a)
  exact funext fun a => f.injective (congrFun hw a)

theorem invertsFull_comp_iff {K : Type*} [DivisionRing K] (f : D →+* K) :
    InvertsFull (f.comp i) ↔ InvertsFull i := by
  exact ⟨fun h n _ _ A ha => (unit_map_iff f (A.map i)).mp (h n A ha),
    fun h n _ _ A ha => (unit_map_iff f (A.map i)).mpr (h n A ha)⟩

end FreeCenter
