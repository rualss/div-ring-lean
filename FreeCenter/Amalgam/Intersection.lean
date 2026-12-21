module

public import FreeCenter.Amalgam.Algebra

/-! Exact intersection of the two factors, for the double-centralizer
argument of `lem:ec`(d). -/

@[expose] public section

namespace FreeCenter.Amalgam

namespace Pair

variable {R : Type*} [Ring R] (P : Pair R)

/-- An element of one factor has filtration level at most one with
the specified final side. -/
theorem one_factor {a : R} {i : Bool} (ha : a ∈ P.side i) :
    (fun _ : Unit => a) ∈ P.endLayer Unit 1 i := by
  have he : (fun _ : Unit => (1 : R)) ∈ P.layer Unit 0 :=
    fun _ _ => ⟨trivial, P.K.one_mem⟩
  have h := mem_extend he ha
  have hc : (fun _ : Unit => (1 : R)) ▷ a = fun _ => a := funext fun _ => one_mul _
  rw [hc] at h
  exact h

theorem intersection [Nontrivial R] : P.side false ⊓ P.side true = P.K := by
  refine le_antisymm ?_ (le_inf (P.le _) (P.le _))
  intro a ha
  by_cases hn : a = 0
  · rw [hn]; exact zero_mem _
  have he : (fun _ : Unit => a) ∈ P.layer Unit 0 := by
    rw [← P.end_inter false 0]
    exact ⟨P.one_factor ha.1, P.one_factor ha.2⟩
  exact (he () hn).2

end Pair

variable {K A B : Type*} [DivisionRing K] [DivisionRing A] [DivisionRing B]
  (f : K →+* A) (g : K →+* B)

/-- Exact equality criterion in the fraction division ring. -/
theorem common_iff (a : A) (b : B) :
    inLeft f g a = inRight f g b ↔ ∃ c : K, f c = a ∧ g c = b := by
  constructor
  · intro h
    have e : left f g a = rightMap f g b := (full f g).injective h
    have he : left f g a ∈ (pair f g).K := by
      rw [← (pair f g).intersection]
      exact ⟨(left f g).mem_range_self _, RingHom.mem_range.mpr ⟨b, e.symm⟩⟩
    obtain ⟨c, hc⟩ := RingHom.mem_range.mp (show left f g a ∈ ((left f g).comp f).range from he)
    exact ⟨c, (left_injective f g) hc,
      (right_injective f g) (((identify f g c).symm.trans hc).trans e)⟩
  · rintro ⟨c, rfl, rfl⟩
    exact agree f g c

universe u

/-- Two copies over a given subring containing the specified field k,
agreeing on exactly the chosen division subring. -/
theorem two_copies {V : Type u} [DivisionRing V] (k : Type*) [Field k] [Algebra k V]
    (E : Subfield V) (hk : ∀ a : k, algebraMap k V a ∈ E) :
    ∃ (W : Type u) (_ : DivisionRing W) (_ : Algebra k W)
      (i j : V →ₐ[k] W), ∀ x, i x = j x ↔ x ∈ E := by
  let f := E.subtype
  let _ := algebra f f k (fun a => ⟨⟨_, hk a⟩, rfl, rfl⟩)
  let i : V →ₐ[k] (model f f).D := { toRingHom := inLeft f f, commutes' _ := rfl }
  let j : V →ₐ[k] (model f f).D :=
    { toRingHom := inRight f f, commutes' a := (agree f f ⟨_, hk a⟩).symm }
  refine ⟨_, inferInstance, inferInstance, i, j, fun x => ?_⟩
  change inLeft f f x = inRight f f x ↔ _
  rw [common_iff]
  exact ⟨fun ⟨c, hc, _⟩ => hc ▸ c.prop, fun hx => ⟨⟨x, hx⟩, rfl, rfl⟩⟩

end FreeCenter.Amalgam
