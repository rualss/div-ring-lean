module

public import FreeCenter.FreeFinite
public import FreeCenter.Split

/-! Simultaneous splitting and changes of variables for the reserve
in `lem:relations` and `aux:reserve`. -/

@[expose] public section

namespace FreeCenter

variable {k A B D ι κ : Type*} [Field k] [DivisionRing A] [DivisionRing B] [DivisionRing D]
  [Algebra k A] [Algebra k B] [Algebra k D]

namespace FreeLetters

variable {i : A →ₐ[k] D} {x : ι → D} {y : κ → D}

/-- Join another family that is free over a field containing all of
the earlier values. -/
theorem join_range {f : B →ₐ[k] D} {j : A →ₐ[k] B} (hx : FreeLetters i x)
    (hy : FreeLetters f y) (hc : f.comp j = i)
    (he : ∀ l, x l ∈ f.toRingHom.fieldRange) : FreeLetters i (Sum.elim x y) := by
  subst i
  choose z hz using fun l => RingHom.mem_fieldRange.mp (he l)
  have he' : f ∘ z = x := funext hz
  rw [← he'] at hx ⊢
  exact ((freeLetters_map_iff f j z).mp hx).join hy

/-- Move a subfamily into the coefficient ring. -/
theorem over_lift (h : FreeLetters i (Sum.elim x y)) :
    FreeLetters (h.reindex Sum.inl Sum.inl_injective).lift y := by
  have hx : FreeLetters i x := h.reindex Sum.inl Sum.inl_injective
  let f := hx.lift
  change FreeLetters f y
  apply FreeLetters.tail (a := freeCoeff k A ι) (x := freeVar k A ι) _ (freeVar_generates _ _ _)
  have he : f.comp (freeCoeff k A ι) = i := AlgHom.ext hx.lift_coeff
  have hv : f ∘ freeVar k A ι = x := funext hx.lift_letter
  rwa [he,hv]

theorem over_subfamily (h : FreeLetters i x) {S : Set ι} {l : ι} (hl : l ∉ S) :
    ∃ f : FreeField k A S →ₐ[k] D, f.comp (freeCoeff k A S) = i ∧
      (∀ j : S, f (freeVar k A S j) = x j) ∧ FreeLetters f (fun _ : Unit => x l) := by
  let e : S ⊕ Unit → ι := Sum.elim Subtype.val (fun _ => l)
  have he : Function.Injective e := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (Subtype.ext hab)
    · exact False.elim (hl ((show a.val = l from hab) ▸ a.prop))
    · exact False.elim (hl ((show l = b.val from hab) ▸ b.prop))
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  have h' : FreeLetters i (Sum.elim (fun j : S => x j) (fun _ : Unit => x l)) := by
    convert h.reindex e he using 1
    funext j
    cases j <;> rfl
  have hx : FreeLetters i (fun j : S => x j) := h'.reindex Sum.inl Sum.inl_injective
  exact ⟨hx.lift, AlgHom.ext hx.lift_coeff, hx.lift_letter, h'.over_lift⟩

/-- Combine an indexed family on S with a new block at one extra index. -/
theorem insert_block {z : ι → κ → D} {S : Set ι} {l : ι}
    (h : FreeLetters i (Sum.elim (fun p : S × κ => z p.1 p.2) (z l))) :
    FreeLetters i (fun p : ↥(insert l S : Set ι) × κ => z p.1 p.2) := by
  classical
  let e (p : ↥(insert l S : Set ι) × κ) : S × κ ⊕ κ :=
    if h : p.1.val = l then .inr p.2 else .inl (⟨p.1.val,p.1.prop.resolve_left h⟩,p.2)
  let r : S × κ ⊕ κ → ι × κ := Sum.elim (fun p => (p.1,p.2)) (fun b => (l,b))
  have hr (p) : r (e p) = (p.1.val,p.2) := by
    unfold e
    split
    · next he => rw [he]; rfl
    · rfl
  have he : Function.Injective e := by
    intro p q hp
    have hh := (hr p).symm.trans ((congrArg r hp).trans (hr q))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Prod.mk.inj hh).2
  convert h.reindex e he using 1
  funext p
  dsimp only [Function.comp_apply, e]
  split
  · next he => rw [he]; rfl
  · rfl

/-- Apply `lem:split` to every letter independently. The splitting
parameters need only belong to the coefficient image. -/
theorem split_all (h : FreeLetters i x) (v : ι → D)
    (hm : ∀ l, v l ∈ i.toRingHom.fieldRange) (ht : ∀ l, Transcendental k (v l)) :
    FreeLetters i (fun p : ι × Bool =>
      pairLetters ((x p.1)^2) (x p.1 * v p.1 * x p.1) p.2) := by
  let z (l : ι) := pairLetters (x l ^ 2) (x l * v l * x l)
  apply FreeLetters.of_finite_left
  intro S hs
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    convert h.reindex (fun p : (∅ : Set ι) × Bool => p.1.val)
      (by intro a; exact False.elim a.1.prop) using 1
    funext p
    exact False.elim p.1.prop
  | @insert l S hl _ ih =>
    obtain ⟨f,hc,hx,hf⟩ := h.over_subfamily hl
    have he (j) : v j ∈ f.toRingHom.fieldRange := by
      obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp (hm j)
      exact RingHom.mem_fieldRange.mpr ⟨_, (DFunLike.congr_fun hc a).trans ha⟩
    obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp (he l)
    change f a = v l at ha
    have hh := split_letter hf ((transcendental_map_iff f).mp (ha.symm ▸ ht l))
    rw [ha] at hh
    apply insert_block (z := z) (i := i) (l := l) (S := S)
    refine ih.join_range hh hc ?_
    rintro ⟨j,b⟩
    have hj : x j ∈ f.toRingHom.fieldRange := RingHom.mem_fieldRange.mpr ⟨_,hx j⟩
    cases b
    · exact pow_mem hj 2
    · exact mul_mem (mul_mem hj (he j)) hj


theorem left_of_sum (h : FreeLetters i (Sum.elim x y)) : FreeLetters i x :=
  h.reindex Sum.inl Sum.inl_injective

theorem swap (h : FreeLetters i (Sum.elim x y)) : FreeLetters i (Sum.elim y x) := by
  convert h.reindex (Equiv.sumComm κ ι) (Equiv.sumComm κ ι).injective using 1
  funext p
  cases p <;> rfl

theorem split_left (h : FreeLetters i (Sum.elim x y)) (v : ι → D)
    (hm : ∀ l, v l ∈ i.toRingHom.fieldRange) (ht : ∀ l, Transcendental k (v l)) :
    FreeLetters i (Sum.elim (fun p : ι × Bool =>
      pairLetters ((x p.1)^2) (x p.1 * v p.1 * x p.1) p.2) y) := by
  have hx := h.left_of_sum
  let f := hx.lift
  have hc : f.comp (freeCoeff k A ι) = i := AlgHom.ext hx.lift_coeff
  refine (hx.split_all v hm ht).join_range (f := f) h.over_lift hc ?_
  rintro ⟨l,b⟩
  have hl : x l ∈ f.toRingHom.fieldRange := RingHom.mem_fieldRange.mpr ⟨_, hx.lift_letter l⟩
  obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp (hm l)
  have he : v l ∈ f.toRingHom.fieldRange :=
    RingHom.mem_fieldRange.mpr ⟨_, (DFunLike.congr_fun hc a).trans ha⟩
  cases b
  · exact pow_mem hl 2
  · exact mul_mem (mul_mem hl he) hl

theorem invert_some (h : FreeLetters i x) (t : ι → Bool) :
    FreeLetters i (fun l => if t l then (x l)⁻¹ else x l) := by
  let a := freeCoeff k A ι
  let z := freeVar k A ι
  let u := fun l => if t l then (z l)⁻¹ else z l
  apply FreeLetters.of_linked h.inverts (linked_coeff i a x u) _ (freeVar_free k A ι).inverts
  intro l
  have he := linked_letter i a x u l
  split
  · next ht =>
      have he' := he.inv_of_specialization h.inverts (show u l ≠ 0 from by
        unfold u; rw [ite_eq_left ht]; exact inv_ne_zero ((freeVar_free k A ι).distinct.2 l))
      rwa [show (u l)⁻¹ = z l from by simp [u, ht]] at he'
  · next ht => rwa [show u l = z l from ite_eq_right ht] at he

theorem scales (h : FreeLetters i x) (a b : ι → Dˣ)
    (ha : ∀ l, (a l : D) ∈ i.toRingHom.fieldRange)
    (hb : ∀ l, (b l : D) ∈ i.toRingHom.fieldRange) :
    FreeLetters i (fun l => a l * x l * b l) := by
  choose p hp using fun l => RingHom.mem_fieldRange.mp (ha l)
  choose q hq using fun l => RingHom.mem_fieldRange.mp (hb l)
  change ∀ l, i (p l) = (a l : D) at hp
  change ∀ l, i (q l) = (b l : D) at hq
  have ht := h.affine p q (fun _ => 0)
    (fun l he => (a l).ne_zero ((hp l).symm.trans (by rw [he,map_zero])))
    (fun l he => (b l).ne_zero ((hq l).symm.trans (by rw [he,map_zero])))
  simpa only [map_zero, add_zero, hp, hq] using ht

end FreeLetters
end FreeCenter
