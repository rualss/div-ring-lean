module

public import FreeCenter.Shift
public import FreeCenter.Conjugation

/-! Realization of k-isomorphisms by conjugation (`lem:conj`, §3). -/

@[expose] public section

namespace FreeCenter

universe u

variable {k P : Type*} [Field k] [DivisionRing P] [Algebra k P]
  {V : Type u} [DivisionRing V] [Algebra k V]

/-- Passing between a unital map central on k and an embedding of
k-algebras, without imposing centrality on the whole image. -/
theorem CentralOver.asAlgebra {W : Type*} [DivisionRing W] {i : V →+* W}
    (hi : CentralOver k i) :
    ∃ (_ : Algebra k W) (f : V →ₐ[k] W), f.toRingHom = i := by
  let _ := (i.comp (algebraMap k V)).toAlgebra' hi
  exact ⟨inferInstance, {toRingHom := i, commutes' _ := rfl}, rfl⟩

/-- Graded extension in `lem:conj`. Use the two embeddings of the same P
given by the graph of the isomorphism between P₁ and P₂. -/
theorem graded_conj_extension {G : Grading V} {H : Grading P}
    (a b : P →ₐ[k] V) (ha : H.Preserves G a.toRingHom) (hb : H.Preserves G b.toRingHom) :
    ∃ (W : Type u) (_ : DivisionRing W) (_ : Algebra k W)
      (L : Grading W) (i : V →ₐ[k] W) (u : Wˣ),
      G.Preserves L i.toRingHom ∧ L.Even u ∧ ∀ x, ad u (i (a x)) = i (b x) := by
  obtain ⟨W, _, L, i, v, hi, hv, he, hc⟩ := graded_conjugator ha hb
  have hs : CentralOver k i := by
    intro c w
    have h := hc (algebraMap k P c) ((a.commutes c).trans (b.commutes c).symm)
      (fun z => by change a _ * z = z * a _; rw [a.commutes]; exact Algebra.commutes c z) w
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, a.commutes] using h
  obtain ⟨_, j, hj⟩ := hs.asAlgebra
  subst i
  exact ⟨W, inferInstance, inferInstance, L, j, v, hi, hv, he⟩

/-- `lem:conj`, first assertion. P need not be finitely generated. -/
theorem conj_extension (a b : P →ₐ[k] V) :
    ∃ (W : Type u) (_ : DivisionRing W) (_ : Algebra k W) (i : V →ₐ[k] W) (u : Wˣ),
      ∀ x, ad u (i (a x)) = i (b x) := by
  have he (f : P →ₐ[k] V) :
      (Grading.trivial P).Preserves (Grading.trivial V) f.toRingHom :=
    fun _ => (map_zero f).symm
  obtain ⟨W, _, _, _, i, v, _, _, hv⟩ := graded_conj_extension a b (he a) (he b)
  exact ⟨W, inferInstance, inferInstance, i, v, hv⟩

theorem centralOver_algHom {W : Type*} [DivisionRing W] [Algebra k W] (i : V →ₐ[k] W) :
    CentralOver k i.toRingHom := by
  intro c w
  change i _ * w = w * i _
  rw [i.commutes]
  exact Algebra.commutes _ _

/-- `lem:conj`, second assertion, by the finite system on generators. -/
theorem EC.conjugate (h : EC k V) (a b : P →ₐ[k] V)
    {X : Set P} (hX : X.Finite) (ht : generated k X = ⊤) :
    ∃ u : Vˣ, ∀ x, ad u (a x) = b x := by
  obtain ⟨_, _, _, i, u, hu⟩ := conj_extension a b
  exact h.conjugate_fg _ (centralOver_algHom i) hX ht a.toRingHom b.toRingHom
    a.commutes b.commutes u hu

theorem GradedEC.conjugate {G : Grading V} {H : Grading P} (h : GradedEC k G)
    (a b : P →ₐ[k] V) (ha : H.Preserves G a.toRingHom) (hb : H.Preserves G b.toRingHom)
    {X : Set P} (hX : X.Finite) (ht : generated k X = ⊤) :
    ∃ u : Vˣ, G.Even u ∧ ∀ x, ad u (a x) = b x := by
  obtain ⟨_, _, _, _, i, u, hi, hu, he⟩ := graded_conj_extension a b ha hb
  exact h.conjugate_fg _ (centralOver_algHom i) hi hX ht a.toRingHom b.toRingHom
    a.commutes b.commutes u hu he

namespace Grading

variable {G : Grading V} {X : Set P}

private theorem from_parities (hk : ∀ c : k, G.Even (algebraMap k V c))
    (a : P →ₐ[k] V) (p : P → Bool) (hp : ∀ x ∈ X, G.HasParity (p x) (a x))
    (ht : generated k X = ⊤) : ∃ H, Grading.Preserves H G a.toRingHom := by
  apply G.restrict
  let Y := Set.range (algebraMap k P) ∪ X
  have he : a.toRingHom.fieldRange = Subfield.closure (a '' Y) := by
    rw [← Subfield.map_top, ← ht]
    exact RingHom.map_field_closure a.toRingHom Y
  intro x
  have hz := a.toRingHom.mem_fieldRange_self x
  rw [he] at hz ⊢
  refine G.proj_mem_closure ?_ hz
  rintro _ ⟨y, hy, rfl⟩
  have h₀ : G.proj (a y) = 0 ∨ G.proj (a y) = a y := by
    rcases hy with ⟨c, rfl⟩ | hy
    · left; rw [a.commutes]; exact hk c
    · have h := hp y hy
      unfold HasParity at h
      split at h
      · exact Or.inr h
      · exact Or.inl h
  rcases h₀ with h | h
  · rw [h]; exact zero_mem _
  · rw [h]; exact Subfield.subset_closure ⟨y, hy, rfl⟩

/-- Matching prescribed parities on generators suffice. No grading on
the common domain is required as an extra hypothesis. -/
theorem match_generators (hk : ∀ c : k, G.Even (algebraMap k V c))
    (a b : P →ₐ[k] V) (p : P → Bool) (ht : generated k X = ⊤)
    (hp : ∀ x ∈ X, G.HasParity (p x) (a x) ∧ G.HasParity (p x) (b x)) :
    ∃ H : Grading P, H.Preserves G a.toRingHom ∧ H.Preserves G b.toRingHom := by
  obtain ⟨H, ha⟩ := from_parities hk a p (fun x hx => (hp x hx).1) ht
  obtain ⟨J, hb⟩ := from_parities hk b p (fun x hx => (hp x hx).2) ht
  have eval {L : Grading P} (f : P →ₐ[k] V) (hf : L.Preserves G f.toRingHom)
      (v : P) (q : Bool) (h : G.HasParity q (f v)) :
      L.proj v = if q then v else 0 := by
    apply f.toRingHom.injective
    rw [← hf]
    unfold HasParity at h
    split at h
    · rw [ite_eq_left ‹q = true›]; exact h
    · rw [ite_eq_right ‹¬q = true›, map_zero]; exact h
  have h : H = J := by
    apply Grading.ext_of_generates (show Subfield.closure _ = ⊤ from ht)
    rintro x (⟨c, rfl⟩ | hx)
    · exact (eval a ha _ false (by rw [a.commutes]; exact hk c)).trans
        (eval b hb _ false (by rw [b.commutes]; exact hk c)).symm
    exact (eval a ha _ _ (hp x hx).1).trans (eval b hb _ _ (hp x hx).2).symm
  subst J
  exact ⟨H, ha, hb⟩

end Grading
/-- The graded clause of `lem:conj` in terms of generators with assigned
parities, both in the extension and after graded EC descent. -/
theorem conjugate_prescribed {G : Grading V} (hk : ∀ c : k, G.Even (algebraMap k V c))
    (a b : P →ₐ[k] V) (p : P → Bool) {X : Set P} (ht : generated k X = ⊤)
    (hp : ∀ x ∈ X, G.HasParity (p x) (a x) ∧ G.HasParity (p x) (b x)) :
    (∃ (W : Type u) (_ : DivisionRing W) (_ : Algebra k W)
      (L : Grading W) (i : V →ₐ[k] W) (u : Wˣ),
      G.Preserves L i.toRingHom ∧ L.Even u ∧ ∀ x, ad u (i (a x)) = i (b x)) ∧
    (GradedEC k G → X.Finite → ∃ u : Vˣ, G.Even u ∧ ∀ x, ad u (a x) = b x) := by
  obtain ⟨_, ha, hb⟩ := Grading.match_generators hk a b p ht hp
  exact ⟨graded_conj_extension a b ha hb, fun h hX => h.conjugate a b ha hb hX ht⟩

/-- Literal subfield formulation of `lem:conj` at lines 333–337.
The two scalar embeddings are recorded via the inclusion and via φ. -/
theorem conjugate_subfields (P₁ P₂ : Subfield V) [Algebra k P₁]
    (φ : P₁ ≃+* P₂)
    (h₁ : ∀ r : k, (algebraMap k P₁ r : V) = algebraMap k V r)
    (h₂ : ∀ r : k, (φ (algebraMap k P₁ r) : V) = algebraMap k V r) :
    (∃ (W : Type u) (_ : DivisionRing W) (_ : Algebra k W) (i : V →ₐ[k] W) (u : Wˣ),
      ∀ x : P₁, ad u (i x) = i (φ x)) ∧
    (EC k V → ∀ X : Set P₁, X.Finite → generated k X = ⊤ →
      ∃ u : Vˣ, ∀ x : P₁, ad u x = φ x) := by
  let a : P₁ →ₐ[k] V := {toRingHom := P₁.subtype, commutes' := h₁}
  let b : P₁ →ₐ[k] V := {toRingHom := P₂.subtype.comp φ.toRingHom, commutes' := h₂}
  exact ⟨conj_extension a b, fun h _ hX ht => h.conjugate a b hX ht⟩

end FreeCenter
