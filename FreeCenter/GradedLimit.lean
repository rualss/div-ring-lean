module

public import FreeCenter.GradedEC
public import FreeCenter.Elementary

/-! Graded amalgamation and the descent in `prop:limit`(d), lines 745–765. -/

@[expose] public section

namespace FreeCenter

universe u v w

variable {E : Type u} {B : Type v} {W : Type w} {k : Type*}
  [DivisionRing E] [DivisionRing B] [DivisionRing W] [Field k]
  {G : Grading B} {H : Grading W}

/-- The two copies in `prop:limit` are conjugate if they agree on the
even part and one has become entirely even. The displayed conjugator
works in characteristic two as well. -/
theorem conjugate_even_copy (f g : B →+* W) (hf : G.Preserves H f)
    (hg : ∀ a, H.Even (g a)) (ha : ∀ a, G.Even a → f a = g a)
    {s : B} (hs : G.Odd s) (hn : s ≠ 0) :
    ∃ u : Wˣ, (u : W) = 1 + g s * (f s)⁻¹ ∧ ∀ x, ad u (f x) = g x := by
  have hn' := (map_ne_zero_iff f f.injective).mpr hn
  let t := g s * (f s)⁻¹
  have hts : t * f s = g s := inv_mul_cancel_right₀ hn' _
  have hne : 1 + t ≠ 0 := by
    intro he
    have e : f s + g s = 0 := by
      simpa only [add_mul, one_mul, hts, zero_mul] using congrArg (· * f s) he
    have hfe : H.Even (f s) := by
      rw [eq_neg_of_add_eq_zero_left e, Grading.Even, map_neg, show H.proj (g s) = 0 from hg s,
        neg_zero]
    exact hfe.not_odd hn' (hf.odd hs)
  let u := Units.mk0 _ hne
  have heven (a : B) (h : G.Even a) : ad u (f a) = g a := by
    have e : f (s⁻¹ * a * s) = g (s⁻¹ * a * s) :=
      ha _ ((hs.inv.mul_even h).mul hs)
    have hta : t * f a = g a * t := by
      change g s * (f s)⁻¹ * f a = g a * (g s * (f s)⁻¹)
      calc
        _ = g s * f (s⁻¹ * a * s) * (f s)⁻¹ := by
          rw [map_mul, map_mul, map_inv₀, mul_assoc (g s) _ (f s)⁻¹,
            mul_inv_cancel_right₀ hn', mul_assoc]
        _ = _ := by
          rw [e, ← map_mul, ← mul_assoc, mul_inv_cancel_left₀ hn, map_mul, mul_assoc]
    rw [ad_eq_iff]
    change (1 + t) * f a = g a * (1 + t)
    rw [add_mul, mul_add, one_mul, mul_one, hta, ha a h]
  have hodd : ad u (f s) = g s := by
    have he : f s * f s = g s * g s := by rw [← map_mul, ← map_mul, ha _ (hs.mul hs)]
    rw [ad_eq_iff]
    change (1 + t) * f s = g s * (1 + t)
    rw [add_mul, mul_add, one_mul, mul_one, hts, add_comm]
    unfold t
    rw [← mul_assoc, ← he, mul_inv_cancel_right₀ hn']
  refine ⟨u, rfl, fun x => ?_⟩
  obtain ⟨⟨a, b⟩, hx, _⟩ := G.odd_decomposition hs hn x
  change (a : B) + (b : B) * s = x at hx
  rw [← hx, map_add, map_mul, map_add, map_mul, heven _ a.prop, heven _ b.prop, hodd,
    map_add, map_mul]

open Term

/-- Two variables in the transfer of `prop:limit`: the conjugator need
not be homogeneous, but the new image of y must be even. -/
def moveSystem (X : Set B) (hX : X.Finite) (y : B) : System B Bool where
  eqs := insert (var false * param y, var true * var false)
    ((fun x : B => (var false * param x, param x * var false)) '' X)
  neqs := {(var false, 0)}
  finite_eqs := (hX.image _).insert _
  finite_neqs := Set.finite_singleton _

theorem moveSystem_solved (X : Set B) (hX : X.Finite) (y : B) (f : B →+* W) (x : Bool → W) :
    (moveSystem X hX y).Solved f x ↔
      (x false * f y = x true * x false ∧ ∀ a ∈ X, x false * f a = f a * x false) ∧
        x false ≠ 0 := by
  simp [moveSystem, System.Solved]

variable [Algebra k B]

/-- An entirely even copy over E suffices to realize `MovesInto` by graded EC. -/
theorem GradedEC.movesInto (h : GradedEC k G) (i : E →+* B) (hi : i.fieldRange = G.even)
    (f g : B →+* W) (hc : CentralOver k f) (hf : G.Preserves H f)
    (hg : ∀ a, H.Even (g a)) (ha : f.comp i = g.comp i)
    {s : B} (hs : G.Odd s) (hn : s ≠ 0) : MovesInto i := by
  have he (a : B) (h : G.Even a) : f a = g a := by
    have ha' : a ∈ i.fieldRange := hi.symm ▸ (G.mem_even.mpr h)
    obtain ⟨b, rfl⟩ := RingHom.mem_fieldRange.mp ha'
    exact DFunLike.congr_fun ha b
  obtain ⟨u, _, hu⟩ := conjugate_even_copy f g hf hg he hs hn
  intro X hX y
  let x : Bool → W := fun b => if b then g y else u
  let p : Bool → Option Bool := fun b => if b then some false else none
  have hx : (moveSystem _ (hX.image i) y).Solved f x := by
    rw [moveSystem_solved]
    refine ⟨⟨(ad_eq_iff _ _ _).mp (hu _), ?_⟩, u.ne_zero⟩
    rintro _ ⟨a, _, rfl⟩
    have he' : f (i a) = g (i a) := DFunLike.congr_fun ha a
    exact (ad_eq_iff _ _ _).mp ((hu (i a)).trans he'.symm)
  have hp : H.Matches p x := by
    rintro (_ | _) b hb
    · contradiction
    · change some false = some b at hb
      cases hb
      exact hg y
  obtain ⟨z, hz, hz'⟩ := h.transfer f hc hf _ p x hx hp
  rw [moveSystem_solved] at hz
  have he' : z true ∈ G.even := hz' true false rfl
  rw [← hi, RingHom.mem_fieldRange] at he'
  obtain ⟨a, hza⟩ := he'
  refine ⟨Units.mk0 _ hz.2, fun b hb => (ad_eq_iff _ _ _).mpr (hz.1.2 _ ⟨b, hb, rfl⟩), a, ?_⟩
  rw [hza, ad_eq_iff]
  exact hz.1.1

/-- The particular graded amalgamation input used at lines 748 and 752.
The given B retains its grading. The second division ring is entirely even. -/
def EvenJoint (k : Type*) [Field k] [Algebra k B] (G : Grading B)
    (i : E →+* B) (j : E →+* W) : Prop :=
  ∃ (L : Type (max v w)) (_ : DivisionRing L) (H : Grading L)
    (f : B →+* L) (g : W →+* L),
    CentralOver k f ∧ G.Preserves H f ∧ (∀ a, H.Even (g a)) ∧ f.comp i = g.comp j

variable [Algebra k E]

/-- At lines 748–750 arbitrary systems over E descend using a graded
amalgam, with every variable required to be even. -/
theorem GradedEC.even_ec (h : GradedEC k G) (i : E →+* B) (hi : i.fieldRange = G.even)
    (joint : ∀ (U : Type u) [DivisionRing U] (j : E →+* U), CentralOver k j →
      EvenJoint k G i j) : EC k E := by
  intro U inst j hj ι _ S x hx
  obtain ⟨L, _, H, f, g, hc, hf, hg, ha⟩ := joint U j hj
  have he : (S.map i).Solved f (g ∘ x) := by
    rwa [System.solved_map, ha, System.solved_comp]
  have hp : H.Matches (fun _ : ι => some false) (g ∘ x) := by
    intro a b hb
    cases hb
    exact hg _
  obtain ⟨y, hy, hy'⟩ := h.transfer f hc hf _ _ _ he hp
  have hr (a : ι) : ∃ z, i z = y a := by
    rw [← RingHom.mem_fieldRange, hi, Grading.mem_even]
    exact hy' a false rfl
  choose z hz using hr
  refine ⟨z, ?_⟩
  rw [System.solved_map, RingHom.id_comp] at hy
  rwa [← S.solved_comp _ i, RingHom.comp_id, show i ∘ z = y from funext hz]

/-- The complete deduction in `prop:limit`(d) for either h. The graded
construction must provide graded EC, a nonzero odd element, the even
inclusion, and the two types of even amalgams. -/
theorem GradedEC.limit [Countable B] (h : GradedEC k G) (i : E →+* B)
    (hi : i.fieldRange = G.even) (hk : ∀ a : k, i (algebraMap k E a) = algebraMap k B a)
    {s : B} (hs : G.Odd s) (hn : s ≠ 0)
    (joint : ∀ (U : Type u) [DivisionRing U] (j : E →+* U), CentralOver k j →
      EvenJoint k G i j)
    (copy : EvenJoint k G i i) :
    EC k E ∧ EC k B ∧ RingElementary i ∧
      ∃ e : E ≃+* B, ∀ a : k, e (algebraMap k E a) = algebraMap k B a := by
  obtain ⟨L, _, H, f, g, hc, hf, hg, ha⟩ := copy
  have hm := h.movesInto i hi f g hc hf hg ha hs hn
  have he := h.even_ec i hi joint
  obtain ⟨e, he'⟩ := hm.equiv_over k hk
  exact ⟨he, he.of_equiv e he', hm.elementary, e, he'⟩

end FreeCenter
