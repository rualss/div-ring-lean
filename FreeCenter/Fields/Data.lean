module

public import FreeCenter.Limit.Segments
public import FreeCenter.Alternating.Basis

/-! The two pieces and their common even coefficient field. These
are the algebraic inputs to `aux:ring` and `lem:amalgam`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

/-- Two quadratic pieces with compatible square and dihedral actions.
The two inclusion maps are allowed to be different. -/
structure Twins (k : Type v) [Field k] where
  E : Type u
  [ringE : DivisionRing E]
  [algE : Algebra k E]
  A : Type u
  [ringA : DivisionRing A]
  [algA : Algebra k A]
  B : Type u
  [ringB : DivisionRing B]
  [algB : Algebra k B]
  f : E →ₐ[k] A
  g : E →ₐ[k] B
  s₀ : Aˣ
  s₁ : Bˣ
  c : Eˣ
  σ : E ≃ₐ[k] E
  τ : E ≃ₐ[k] E
  GA : Grading A
  GB : Grading B
  even₀ : f.toRingHom.fieldRange = GA.even
  even₁ : g.toRingHom.fieldRange = GB.even
  odd₀ : GA.Odd s₀
  odd₁ : GB.Odd s₁
  fixed : σ c = c
  flip : ∀ a, τ (σ a) = σ.symm (τ a)
  square₀ : umap f c = s₀^2
  square₁ : umap g c = s₁^2
  conj₀ : ∀ a, ad s₀ (f a) = f (τ a)
  conj₁ : ∀ a, ad s₁ (g a) = g (σ (τ a))
  repr₀ : ∀ x : A, ∃! p : E × E, f p.1 + f p.2 * s₀ = x
  repr₁ : ∀ x : B, ∃! p : E × E, g p.1 + g p.2 * s₁ = x

attribute [instance] Twins.ringE Twins.algE Twins.ringA Twins.algA Twins.ringB Twins.algB

/-- The witnesses from `prop:limit`, with exactly the same E and c. -/
abbrev Limits.twins {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι}
    {I : IntervalChain S} (L : Limits I) : Twins.{u} k where
  E := L.E
  A := L.B₀.D
  B := L.B₁.D
  f := L.B₀.inc
  g := L.inc₁
  s₀ := L.B₀.s
  s₁ := L.B₁.s
  c := L.c
  σ := L.σ
  τ := L.τ
  GA := L.B₀.G
  GB := L.B₁.G
  even₀ := L.B₀.even
  even₁ := L.range₁
  odd₀ := L.B₀.odd
  odd₁ := L.B₁.odd
  fixed := L.sigma_c
  flip := L.tau_sigma
  square₀ := L.B₀.inc_c
  square₁ := L.square₁
  conj₀ a := (L.B₀.inc_theta a).symm
  conj₁ := L.action₁
  repr₀ := L.B₀.decomposition
  repr₁ := L.second.decomposition

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)

/-- R as the actual ring coproduct. -/
def R := Product T.f.toRingHom T.g.toRingHom

instance : Ring T.R := inferInstanceAs (Ring (Product T.f.toRingHom T.g.toRingHom))
instance : Nontrivial T.R := inferInstanceAs (Nontrivial (Product T.f.toRingHom T.g.toRingHom))

def i₀ : T.A →+* T.R := Amalgam.left T.f.toRingHom T.g.toRingHom
def i₁ : T.B →+* T.R := rightMap T.f.toRingHom T.g.toRingHom
def i : T.E →+* T.R := T.i₀.comp T.f.toRingHom

theorem agree (a : T.E) : T.i₀ (T.f a) = T.i₁ (T.g a) :=
  identify T.f.toRingHom T.g.toRingHom a

theorem i_left (a : T.E) : T.i₀ (T.f a) = T.i a := rfl
theorem i_right (a : T.E) : T.i₁ (T.g a) = T.i a := (T.agree a).symm

theorem outside {E R : Type*} [DivisionRing E] [DivisionRing R] (i : E →+* R)
    {s : Rˣ} (hs : ∀ x, ∃! p : E × E, i p.1 + i p.2 * s = x) (a : E) : i a ≠ s := by
  intro he
  have hh := (hs s).unique (y₁ := (a,0)) (by simp [he]) (y₂ := (0,1)) (by simp)
  exact zero_ne_one (congrArg Prod.snd hh)

theorem side_inverse {D : Type*} [DivisionRing D] (j : D →+* T.R) (x : T.R)
    (h : x ∈ j.range) (hx : x ≠ 0) : ∃ y ∈ j.range, x*y = 1 ∧ y*x = 1 := by
  obtain ⟨a,rfl⟩ := h
  have hn := (map_ne_zero_iff j j.injective).mp hx
  exact ⟨_, j.mem_range_self a⁻¹, by rw [← map_mul,mul_inv_cancel₀ hn,map_one],
    by rw [← map_mul,inv_mul_cancel₀ hn,map_one]⟩

def letters : Bool → T.R
  | false => T.i₀ T.s₀
  | true => T.i₁ T.s₁

/-- The quadratic pair to which all the alternating-word results apply. -/
def alt : Alternating T.E T.R where
  P := Amalgam.pair T.f.toRingHom T.g.toRingHom
  base := T.i
  range := rfl
  s := T.letters
  mem := by
    rintro (_ | _)
    · exact T.i₀.mem_range_self _
    · exact T.i₁.mem_range_self _
  outside := by
    intro b hb
    obtain ⟨a,ha⟩ := RingHom.mem_range.mp (show T.letters b ∈ T.i.range from hb)
    change T.i a = T.letters b at ha
    cases b
    · exact outside T.f.toRingHom T.repr₀ a (T.i₀.injective ha)
    · rw [← T.i_right] at ha
      exact outside T.g.toRingHom T.repr₁ a (T.i₁.injective ha)
  φ b := if b then (T.τ.trans T.σ).toRingEquiv else T.τ.toRingEquiv
  exchange := by
    rintro (_ | _) a
    · change T.i₀ T.s₀ * T.i a = T.i (T.τ a) * T.i₀ T.s₀
      rw [← T.i_left,← T.i_left,← map_mul,← map_mul,(ad_eq_iff ..).mp (T.conj₀ a)]
    · change T.i₁ T.s₁ * T.i a = T.i (T.σ (T.τ a)) * T.i₁ T.s₁
      rw [← T.i_right,← T.i_right,← map_mul,← map_mul,(ad_eq_iff ..).mp (T.conj₁ a)]
  split := by
    rintro (_ | _) x hx
    · obtain ⟨a,rfl⟩ := RingHom.mem_range.mp (show x ∈ T.i₀.range from hx)
      obtain ⟨⟨b,c⟩,rfl,_⟩ := T.repr₀ a
      exact ⟨b,c,by rw [map_add,map_mul]; rfl⟩
    · obtain ⟨a,rfl⟩ := RingHom.mem_range.mp (show x ∈ T.i₁.range from hx)
      obtain ⟨⟨b,c⟩,rfl,_⟩ := T.repr₁ a
      exact ⟨b,c,by rw [map_add,map_mul,← T.i_right,← T.i_right]; rfl⟩
  inverse := by
    rintro (_ | _)
    · exact T.side_inverse T.i₀
    · exact T.side_inverse T.i₁

instance : NoZeroDivisors T.R := T.alt.domain

instance : OreLocalization.OreSet (nonZeroDivisors T.R) := T.alt.oreSet

theorem coproduct {W : Type*} [Ring W] (a : T.A →+* W) (b : T.B →+* W)
    (he : a.comp T.f.toRingHom = b.comp T.g.toRingHom) :
    ∃! f : T.R →+* W, f.comp T.i₀ = a ∧ f.comp T.i₁ = b :=
  Amalgam.coproduct a b he

end Twins
end
end FreeCenter
