module

public import FreeCenter.SkewPowers
public import FreeCenter.FreeSupport

/-! Independence and evaluation of skew group variables for
`lem:params` and `con:initial`. -/

@[expose] public section

namespace FreeCenter

variable {A B D G : Type*} [DivisionRing A] [DivisionRing B] [DivisionRing D] [Group G]

/-- Left independence of the designated units over a coefficient embedding. -/
def IndependentUnits (i : A →+* D) (u : G →* Dˣ) : Prop :=
  ∀ (s : Finset G) (a : G → A), ∑ g ∈ s, i (a g) * u g = (0 : D) → ∀ g ∈ s, a g = 0

/-- Adjoin a commuting Laurent generator to an existing group of units. -/
def withPowers (u : G →* Dˣ) (z : Dˣ) (h : ∀ g, Commute z (u g)) :
    G × Multiplicative ℤ →* Dˣ where
  toFun p := u p.1 * z ^ p.2.toAdd
  map_one' := by simp
  map_mul' x y := by
    change u (x.1 * y.1) * z ^ (x.2*y.2).toAdd = _
    rw [map_mul, toAdd_mul, zpow_add]
    rw [mul_assoc, ← mul_assoc (u y.1), ((h y.1).zpow_left x.2.toAdd).symm.eq,
      mul_assoc, ← mul_assoc (u x.1)]

theorem IndependentUnits.restrict {i : B →+* D} {u : G →* Dˣ} (hu : IndependentUnits i u)
    (j : A →+* B) : IndependentUnits (i.comp j) u := by
  intro s a he g hg
  exact (map_eq_zero_iff j j.injective).mp (hu _ (j ∘ a) he g hg)

theorem IndependentUnits.withPowers {i : A →+* B} {u : G →* Bˣ} (hu : IndependentUnits i u)
    {k : Type*} [Field k] [Algebra k B] [Algebra k D]
    (j : B →ₐ[k] D) (z : Dˣ) (hz : IndependentPowers j.toRingHom (z : D))
    (h : ∀ g, Commute z (mapUnits j u g)) :
    IndependentUnits (j.toRingHom.comp i) (FreeCenter.withPowers (mapUnits j u) z h) := by
  classical
  intro s a he p hp
  let t := s.image Prod.fst
  let v := s.image Prod.snd
  let b (g : G) (n : Multiplicative ℤ) := if (g,n) ∈ s then a (g,n) else 0
  let c (n) := ∑ g ∈ t, i (b g n) * (u g : B)
  have hc : ∑ n ∈ v, j.toRingHom (c n) * (z : D) ^ n.toAdd = 0 := by
    have hs : s ⊆ t ×ˢ v := fun q hq => Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
    let r (q : G × Multiplicative ℤ) :=
      j.toRingHom (i (b q.1 q.2)) * (FreeCenter.withPowers (mapUnits j u) z h q : D)
    have he' : ∑ q ∈ s, r q = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun q hq => ?_) he
      simp only [r, b, Prod.mk.eta, hq, ↓reduceIte, RingHom.comp_apply]
    have h₁ : ∑ q ∈ t ×ˢ v, r q = 0 := by
      rw [← Finset.sum_subset hs, he']
      intro q _ hn
      simp [r, b, hn]
    rw [Finset.sum_product, Finset.sum_comm] at h₁
    refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) h₁
    unfold c
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    change j.toRingHom (i (b g n) * ↑(u g)) * _ =
      j.toRingHom (i (b g n)) * (↑(mapUnits j u g * z ^ n.toAdd) : D)
    rw [map_mul, mul_assoc, Units.val_mul, Units.val_zpow_eq_zpow_val]
    rfl
  have he' := hz.reindex Multiplicative.toAdd Multiplicative.toAdd.injective v c hc
  have h₀ := he' p.2 (Finset.mem_image_of_mem _ hp)
  have := hu t (fun g => b g p.2) h₀ p.1 (Finset.mem_image_of_mem _ hp)
  simpa only [b, Prod.mk.eta, hp, ↓reduceIte] using this

namespace SkewGroup

open SkewMonoidAlgebra

variable [MulSemiringAction G A]

/-- Independence in any faithful realization of the skew ring. -/
theorem independent (f : SkewMonoidAlgebra A G →+* D) (hf : Function.Injective f) :
    IndependentUnits (constants f) (shifts f) := by
  classical
  intro s a he g hg
  have hz : ∑ j ∈ s, single j (a j) = (0 : SkewMonoidAlgebra A G) := by
    apply hf
    rw [_root_.map_sum, map_zero]
    simpa only [single_image] using he
  have h := congrArg (fun z : SkewMonoidAlgebra A G => coeffAddEquiv z g) hz
  rw [_root_.map_sum, map_zero, sum_apply, zero_apply, Finset.sum_eq_single_of_mem g hg] at h
  · exact (show coeffAddEquiv (single g (a g)) g = a g from Finsupp.single_eq_same).symm.trans h
  · intro l _ hl
    exact Finsupp.single_eq_of_ne hl.symm

theorem substitute_injective (i : A →+* D) (u : G →* Dˣ)
    (hu : ∀ g a, i (g • a) = ad (u g) (i a)) (hi : IndependentUnits i u) :
    Function.Injective (substitute i u hu) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have he : ∑ g ∈ a.support, i (a.coeff g) * u g = (0 : D) := ha
  apply SkewMonoidAlgebra.ext
  intro g
  by_cases hg : g ∈ a.support
  · exact hi _ _ he g hg
  exact notMem_support_iff.mp hg

end SkewGroup
end FreeCenter
