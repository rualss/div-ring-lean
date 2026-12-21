module

public import FreeCenter.ReflectedLetters
public import FreeCenter.ECFour

/-! The two families to identify in the construction of
`lem:reflect`, with the change of side for the second reserve. -/

@[expose] public section

namespace FreeCenter

variable {k A B D ι κ : Type*} [Field k] [DivisionRing A] [DivisionRing B] [DivisionRing D]
  [Algebra k A] [Algebra k B] [Algebra k D]

/-- Inner automorphism as a k-algebra map. -/
def adAlg (k : Type*) [Field k] [Algebra k D] (u : Dˣ) : D →ₐ[k] D where
  toRingHom := (ad u).toRingHom
  commutes' r := (ad_eq_iff _ _ _).mpr (Algebra.commutes r _).symm

/-- The order on the four families in lines 464 and 470. -/
def rowFamily (l h : ι → D) (w z : κ → D) : ((ι ⊕ ι) ⊕ κ) ⊕ κ → D :=
  Sum.elim (Sum.elim (Sum.elim l h) w) z

theorem FreeLetters.change_order {f : A →ₐ[k] D} {x y : ι ⊕ κ → D}
    (h : FreeLetters f (Sum.elim x y)) : FreeLetters f
      (rowFamily (x ∘ Sum.inl) (y ∘ Sum.inl) (x ∘ Sum.inr) (y ∘ Sum.inr)) := by
  let e : ((ι ⊕ ι) ⊕ κ) ⊕ κ → (ι ⊕ κ) ⊕ (ι ⊕ κ)
    | .inl (.inl (.inl a)) => .inl (.inl a)
    | .inl (.inl (.inr a)) => .inr (.inl a)
    | .inl (.inr b) => .inl (.inr b)
    | .inr b => .inr (.inr b)
  have he : Function.Injective e := by
    rintro (((a | a) | a) | a) (((b | b) | b) | b) <;> simp [e]
  convert h.reindex e he using 1
  funext a
  rcases a with (((a | a) | a) | a) <;> rfl

theorem Grading.Odd.conj_even {G : Grading B} {s : Bˣ} (hs : G.Odd s)
    {x : B} (hx : G.Even x) : G.Even (ad s x) := by
  rw [ad_apply']
  exact (hs.mul_even hx).mul hs.inv

/-- Change from the reserve θ(W) over the left copy to W over the
right copy using θ² = Ad_c and c in the left copy. -/
theorem FreeLetters.reflect_back {f : A →ₐ[k] D} {w : κ → D} {s : Dˣ}
    (h : FreeLetters f (ad s ∘ w)) {c : A} (hc : f c = (s : D) * s) :
    FreeLetters ((adAlg k s).comp f) w := by
  have hn : c ≠ 0 := by
    intro he
    rw [he, map_zero] at hc
    exact (mul_ne_zero s.ne_zero s.ne_zero) hc.symm
  let a := Units.mk0 _ hn
  have h₁ := (freeLetters_map_iff (adAlg k s⁻¹) _ _).mpr h
  have h₂ := h₁.mono (adAlg k a)
  have he : ((adAlg k s⁻¹).comp f).comp (adAlg k a) = (adAlg k s).comp f := by
    ext x
    change ad s⁻¹ (f (ad a x)) = ad s (f x)
    have ha : Units.map f.toRingHom.toMonoidHom a = s*s := Units.ext hc
    rw [ad_map, ha, ← ad_mul, inv_mul_cancel_left]
  have hw : adAlg k s⁻¹ ∘ (ad s ∘ w) = w := by
    funext j
    change ad s⁻¹ (ad s (w j)) = _
    rw [← ad_mul, inv_mul_cancel, ad_one]
  rwa [he, hw] at h₂

/-- Step 2 of `lem:reflect`. The two nonzero odd factors for a row
are s⁻¹a and bs. For a reserve they are s and s⁻¹. -/
theorem free_row_family {G : Grading B} (hk : ∀ t : k, G.Even (algebraMap k B t))
    (f : A →ₐ[k] B) (hf : ∀ t, G.Even (f t)) {s : Bˣ} (hs : G.Odd s)
    (a b : ι → Bˣ) (d : ι → B) (ha : ∀ l, G.Even (a l)) (hb : ∀ l, G.Even (b l))
    (hd : ∀ l, G.Even (d l)) (i : B →ₐ[k] D)
    (x : ι → D) (z : κ → D) (hx : FreeLetters i (Sum.elim x z)) :
    let u := Units.map i.toRingHom.toMonoidHom s
    FreeLetters (i.comp f) (rowFamily x (fun l => ad u⁻¹ (i (a l) * x l * i (b l) + i (d l)))
      z (ad u ∘ z)) := by
  let p : ι ⊕ κ → B := Sum.elim (fun l => (s : B)⁻¹ * a l) (fun _ => s)
  let q : ι ⊕ κ → B := Sum.elim (fun l => (b l : B) * s) (fun _ => (s : B)⁻¹)
  let r : ι ⊕ κ → B := Sum.elim (fun l => ad s⁻¹ (d l)) (fun _ => 0)
  have hsi : G.Odd (↑s⁻¹ : B) := by rw [Units.val_inv_eq_inv_val]; exact hs.inv
  have h := hx.reflected G hk f hf p q r
    (by rintro (l | _); exact hs.inv.mul_even (ha l); exact hs)
    (by rintro (l | _); exact (hb l).mul_odd hs; exact hs.inv)
    (by rintro (l | _); exact hsi.conj_even (hd l); exact map_zero _)
    (by rintro (l | _); exact mul_ne_zero (inv_ne_zero s.ne_zero) (a l).ne_zero; exact s.ne_zero)
    (by rintro (l | _); exact mul_ne_zero (b l).ne_zero s.ne_zero; exact inv_ne_zero s.ne_zero)
  dsimp only
  convert h.change_order using 1
  funext j
  rcases j with (((l | l) | j) | j)
  · rfl
  · simp only [rowFamily, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, p, q, r, ad_apply,
      inv_inv, ← map_inv, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Units.val_inv_eq_inv_val, map_mul i, map_inv₀,
      add_mul, mul_add, mul_assoc]
  · rfl
  · simp only [rowFamily, Function.comp_apply, Sum.elim_inr, p, q, r,
      ad_apply', Units.coe_map, map_inv₀, map_zero, add_zero]
    rfl

end FreeCenter
