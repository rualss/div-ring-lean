module

public import FreeCenter.LocalFractions
public import FreeCenter.Amalgam.Existence
public import FreeCenter.Hughes.Result

/-! The universal property by specialization for all full-matrix
fraction models used in `base:cohn`, `def:free` and `rem:L537`. -/

@[expose] public section

namespace FreeCenter

variable {D K : Type*} [DivisionRing D] [DivisionRing K]

theorem freeInclusion_universal (k A ι : Type*) [Field k] [DivisionRing A] [Algebra k A] :
    UniversalFraction (freeInclusion k A ι).toRingHom :=
  (freeInclusion_full k A ι).universal

/-- `def:free` with an arbitrary model of the universal division
ring defined by local specializations. -/
theorem freeLetters_iff_universal {k A ι : Type*} [Field k] [DivisionRing A]
    [Algebra k A] [Algebra k D] (a : A →ₐ[k] D) (x : ι → D)
    {f : LetterRing k A ι →+* K} (hf : UniversalFraction f) :
    FreeLetters a x ↔ ∃ e : K ≃+* letterField a x,
      (∀ r, (e (f (LetterRing.coeff k A ι r)) : D) = a r) ∧
      (∀ l, (e (f (LetterRing.letter k A ι l)) : D) = x l) :=
  freeLetters_iff_equiv a x (hf.full (freeInclusion_full k A ι))

/-- Universality over an arbitrary shared division subring. -/
theorem Amalgam.universal_fraction {A B : Type*} [DivisionRing A] [DivisionRing B]
    (f : K →+* A) (g : K →+* B) : UniversalFraction (Amalgam.model f g).of :=
  (Amalgam.full f g).universal

/-- The nonabelian shift construction has the same universal
property for every action and every free group. -/
theorem Hughes.universal_fraction (A G : Type*) [DivisionRing A] [Group G]
    [IsFreeGroup G] [MulSemiringAction G A] : UniversalFraction (Hughes.ofRing A G) :=
  (Hughes.full A G).universal

end FreeCenter
