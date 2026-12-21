module

public import FreeCenter.Hughes.Order
public import FreeCenter.Hughes.Slices

/-! The projection at a free generator almost commutes with the
action of a linear pencil (`rem:L537`). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


open SkewGroup
variable {G A : Type*} [Group G] [DivisionRing A] [MulSemiringAction G A]
  {ι : Type*} (b : FreeGroupBasis ι G)

local notation "R" => SkewMonoidAlgebra A G

/-- Entries with support in the identity and positive free generators. -/
def Pencil (x : R) : Prop :=
  ∀ g, x.coeff g ≠ 0 → g = 1 ∨ g ∈ Set.range b

theorem regular (i : ι) : b i ≠ 1 := fun h =>
  FreeGroup.of_ne_one i ((b.repr_apply_coe i).symm.trans (by rw [h,map_one]))

variable [DecidableEq ι]

/-- The component beyond the edge from the identity to b i. -/
def gate (i : ι) := {g | (b.repr g).toWord.head? = some (i,true)}

theorem one_out (i : ι) : 1 ∉ gate b i := by
  simp [gate]

theorem gate_generator (i j : ι) : b j ∈ gate b i ↔ b j = b i := by
  simp [gate, b.injective.eq_iff]

theorem gate_step (i j : ι) {x : G} (hx : x ≠ 1) :
    x * b j ∈ gate b i ↔ x ∈ gate b i := by
  have hn : (b.repr x).toWord ≠ [] :=
    mt FreeGroup.toWord_eq_nil_iff.mp (fun h => hx (b.repr.injective (h.trans (map_one _).symm)))
  simp only [gate,Set.mem_ofPred_eq,map_mul,b.repr_apply_coe,FreeGroup.of,
    FreeGroup.toWord_mul_mk_eq]
  cases he : (b.repr x).toWord with
  | nil => exact (hn he).elim
  | cons p l =>
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Bool.not_true]
      split
      · next h =>
        have hp := Option.some.inj h
        simp [hp]
      · simp
    | cons q l =>
      split <;> simp

theorem gate_iff (i : ι) {x g : G} (hx : x ≠ 1) (hg : g = 1 ∨ g ∈ Set.range b) :
    x * g ∈ gate b i ↔ x ∈ gate b i := by
  rcases hg with rfl|⟨j,rfl⟩
  · rw [mul_one]
  exact gate_step b i j hx

theorem gate_short (i : ι) {g : G} (hg : g = 1 ∨ g ∈ Set.range b) :
    g ∈ gate b i ↔ g = b i := by
  rcases hg with rfl|⟨j,rfl⟩
  · exact iff_of_false (one_out b i) (Ne.symm (regular b i))
  exact gate_generator b i j

end Hughes
end
end FreeCenter
