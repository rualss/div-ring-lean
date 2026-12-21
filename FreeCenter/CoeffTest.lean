module

public import FreeCenter.FreeOrbits

/-! The skew-ring test representation from `lem:coeff`, lines 526–535.
Its injectivity follows from rational specialization back to the original
ring, including the case of no free letters. -/

@[expose] public section

namespace FreeCenter.SkewGroup

open LetterRing

/-- The coefficient diagram of the two skew ring embeddings. The
condition on A is stability under G. No restriction on the group has
been imposed at this stage. -/
structure CoeffData (k A G ι B K D : Type*) [Field k] [DivisionRing A] [Group G]
    [DivisionRing B] [DivisionRing K] [DivisionRing D]
    [Algebra k A] [Algebra k B] [Algebra k K] [Algebra k D] [MulSemiringAction G B] where
  a : A →ₐ[k] B
  x : G × ι → B
  free : FreeLetters a x
  gen : letterField a x = ⊤
  stable : ∀ g : G, ∀ t, ∃ t', g • a t = a t'
  shift : ∀ g : G, ∀ p : G × ι, g • x p = x (g*p.1, p.2)
  i : A →ₐ[k] K
  u : G →* Kˣ
  genK : Subfield.closure (Set.range i ∪ Set.range fun g => (u g : K)) = ⊤
  j : K →ₐ[k] D
  l : B →ₐ[k] D
  agree : ∀ t, l (a t) = j (i t)
  r : SkewMonoidAlgebra B G →+* D
  inj : Function.Injective r
  coeff : ∀ t, constants r t = l t
  group : ∀ g, shifts r g = mapUnits j u g

namespace CoeffData

variable {k A G ι B K D : Type*} [Field k] [DivisionRing A] [Group G]
    [DivisionRing B] [DivisionRing K] [DivisionRing D]
    [Algebra k A] [Algebra k B] [Algebra k K] [Algebra k D] [MulSemiringAction G B]
    (H : CoeffData k A G ι B K D)

local notation "F" => FreeField k K ι
local notation "c" => freeCoeff k K ι
local notation "Z" => freeVar k K ι

def y (a : ι) := H.l (H.x (1,a))

theorem equivariant (g : G) (x : B) : H.l (g • x) = ad (mapUnits H.j H.u g) (H.l x) := by
  rw [← H.group, ← H.coeff, ← H.coeff, shift_action]

theorem orbit (p : G × ι) : H.l (H.x p) = ad (mapUnits H.j H.u p.1) (H.y p.2) := by
  rw [y, ← H.equivariant, H.shift, mul_one]

/-- The test values of all the X letters are jointly free. -/
theorem tests_free :
    FreeLetters ((c).comp H.i) (fun p : G × ι => ad (mapUnits c H.u p.1) (Z p.2)) := by
  apply free_orbit H.i H.j H.u H.y
  have he : H.l.comp H.a = H.j.comp H.i := AlgHom.ext H.agree
  have he' : H.l ∘ H.x = fun p => ad (mapUnits H.j H.u p.1) (H.y p.2) := funext H.orbit
  rw [← he, ← he']
  exact (freeLetters_map_iff H.l _ _).mpr H.free

theorem test_map :
    ∃ t : B →ₐ[k] F, (∀ a, t (H.a a) = c (H.i a)) ∧
      (∀ p, t (H.x p) = ad (mapUnits c H.u p.1) (Z p.2)) ∧
      (∀ g : G, ∀ b, t (g • b) = ad (mapUnits c H.u g) (t b)) := by
  obtain ⟨t, ht, hx⟩ := H.free.transfer H.gen H.tests_free
  refine ⟨t, ht, hx, fun g => ?_⟩
  let f := t.toRingHom.comp (MulSemiringAction.toRingHom G B g)
  let d := (ad (mapUnits c H.u g)).toRingHom.comp t.toRingHom
  have he : f = d := by
    apply RingHom.eq_of_eqOn_of_field_closure_eq_top (show Subfield.closure _ = ⊤ from H.gen)
    rintro _ (⟨a, rfl⟩ | ⟨p, rfl⟩)
    · obtain ⟨a', ha'⟩ := H.stable g a
      have hw : H.i a' = ad (H.u g) (H.i a) := by
        apply H.j.toRingHom.injective
        change H.j _ = H.j _
        rw [← H.agree, ← ha', H.equivariant, H.agree, ad_map]
        rfl
      change t (g • H.a a) = ad _ (t (H.a a))
      rw [ha', ht, ht]
      change c (H.i a') = ad _ (c (H.i a))
      rw [hw, ad_map]
      rfl
    · change t (g • H.x p) = ad _ (t (H.x p))
      rw [H.shift, hx, hx, map_mul, ad_mul]
  exact DFunLike.congr_fun he

/-- Extend to the skew group ring. A nonzero image in D forces a
nonzero image in the test field by the full-matrix criterion. -/
theorem test_embedding :
    ∃ f : SkewMonoidAlgebra B G →+* F, Function.Injective f ∧
      (∀ a, constants f (H.a a) = c (H.i a)) ∧
      (∀ g, shifts f g = mapUnits c H.u g) ∧
      (∀ l, constants f (H.x (1,l)) = Z l) := by
  obtain ⟨t, ht, hx, hact⟩ := H.test_map
  let f := substitute t.toRingHom (mapUnits c H.u) hact
  have hs (g : G) (b : B) : f (SkewMonoidAlgebra.single g b) = t b * c (H.u g) :=
    substitute_single _ _ hact _ _
  have hf (b) : constants f b = t b := by
    rw [constants_apply, hs, map_one, Units.val_one, map_one, mul_one]
  have hg (g) : shifts f g = mapUnits c H.u g := by
    apply Units.ext
    rw [shift_apply, hs, map_one, one_mul]
    rfl
  refine ⟨f, ?_, fun a => (hf _).trans (ht a), hg, fun l => ?_⟩
  · let I := (eval c Z).toRingHom
    let J := (eval H.j H.y).toRingHom
    have hu : InvertsFull I := (freeVar_free k K ι).inverts
    have link (b : B) : Linked I J (t b) (H.l b) := by
      apply linked_generated hu t.toRingHom H.l.toRingHom
        (show Subfield.closure _ = ⊤ from H.gen) _ b
      rintro _ (⟨a, rfl⟩ | ⟨p, rfl⟩)
      · change Linked _ _ (t (H.a a)) (H.l (H.a a))
        rw [ht, H.agree]; exact linked_coeff _ _ _ _ _
      · change Linked _ _ (t (H.x p)) (H.l (H.x p))
        rw [hx, H.orbit]; exact linked_conjugates _ _ _ _ _ _
    have hl (z) : Linked I J (f z) (H.r z) := by
      induction z using SkewMonoidAlgebra.induction_on' with
      | single g b =>
        rw [hs, single_image H.r, H.group, mapUnits_apply, H.coeff]
        exact (link b).mul (linked_coeff c H.j Z H.y _)
      | add a b ha hb => rw [map_add, map_add]; exact ha.add hb
    intro a b hab
    by_contra hn
    have hn' := (map_ne_zero_iff _ H.inj).mpr (sub_ne_zero.mpr hn)
    have hne := ((hl (a-b)).unit_of_specialization hu (isUnit_iff_ne_zero.mpr hn')).ne_zero
    exact hne (by rw [map_sub, hab, sub_self])
  · rw [hf, hx, map_one, ad_one]

/-- The noncommutative fraction argument of `rem:L537`. Given the
full-matrix fractions of the large skew ring, inversion of coefficients
is legitimate by simultaneous Schur elimination. -/
theorem of_full (hr : InvertsFull H.r) : FreeLetters H.j H.y := by
  obtain ⟨f, _, hf, hg, hz⟩ := H.test_embedding
  have he (x : K) : Linked H.r f (H.j x) (c x) := by
    apply linked_generated hr H.j.toRingHom (c).toRingHom H.genK _ x
    rintro _ (⟨a, rfl⟩ | ⟨g, rfl⟩)
    · change Linked _ _ (H.j (H.i a)) (c (H.i a))
      rw [← H.agree, ← H.coeff, ← hf]
      exact Linked.scalar H.r f (SkewMonoidAlgebra.single 1 _)
    · have h₁ : H.r (SkewMonoidAlgebra.single g 1) = H.j (H.u g) :=
        congrArg Units.val (H.group g)
      have h₂ : f (SkewMonoidAlgebra.single g 1) = c (H.u g) :=
        congrArg Units.val (hg g)
      change Linked _ _ (H.j (H.u g)) (c (H.u g))
      rw [← h₁, ← h₂]
      exact Linked.scalar ..
  apply FreeLetters.of_linked hr he _ (freeVar_free k K ι).inverts
  intro l
  rw [y, ← H.coeff, ← hz]
  exact Linked.scalar H.r f (SkewMonoidAlgebra.single 1 _)

/-- For Ore fractions the faithful test representation extends to all
fractions. Comparing on coefficients and shifts proves `lem:coeff`. -/
theorem of_lift
    (lift : ∀ f : SkewMonoidAlgebra B G →+* F, Function.Injective f →
      ∃ g : D →+* F, ∀ x, g (H.r x) = f x) : FreeLetters H.j H.y := by
  obtain ⟨f, hi, hf, hg, hz⟩ := H.test_embedding
  obtain ⟨g, he⟩ := lift f hi
  have hj : g.comp H.j.toRingHom = (c).toRingHom := by
    apply RingHom.eq_of_eqOn_of_field_closure_eq_top H.genK
    rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩)
    · change g (H.j (H.i a)) = c (H.i a)
      rw [← H.agree, ← H.coeff, constants_apply, he]
      exact hf a
    · change g (H.j (H.u l)) = c (H.u l)
      rw [← mapUnits_apply, ← H.group, shift_apply, he]
      exact congrArg Units.val (hg l)
  have hy (l) : g (H.y l) = Z l := by
    rw [y, ← H.coeff, constants_apply, he]
    exact hz l
  have hm : g.comp (eval H.j H.y).toRingHom = (eval c Z).toRingHom := by
    apply LetterRing.hom_ext
    · intro a
      change g (eval _ _ _) = eval _ _ _
      rw [eval_coeff, eval_coeff]
      exact DFunLike.congr_fun hj a
    · intro l
      change g (eval _ _ _) = eval _ _ _
      rw [eval_letter, eval_letter, hy]
  rw [freeLetters_iff_inverts, ← invertsFull_comp_iff g, hm]
  exact (freeVar_free k K ι).inverts

end CoeffData
end FreeCenter.SkewGroup
