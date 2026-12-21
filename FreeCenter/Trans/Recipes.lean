module

public import FreeCenter.Trans.Bands

/-! Simultaneous term descriptions and zero specializations over the
central support interval of `prop:trans`, lines 1415–1425. Each term
works for every choice of its eventual table number. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : Intervals S}

namespace Limits

variable (L : Limits I.toIntervalChain)

open FreeCenter.Trans

abbrev middle (r : ℕ) := L.interval (-(r:ℤ)) (2*r)
abbrev ground (s : ℕ) := L.band (-(s:ℤ)) (2*s)

def family (s r : ℕ) (p : fringe s r r × Bundle) := L.fresh (2*r) p.1 p.2

abbrev source (s r : ℕ) := (LetterRing.eval (L.middle s) (L.family s r)).toRingHom
abbrev target (s r : ℕ) :=
  (LetterRing.eval (L.middle s) (fun _ : fringe s r r × Bundle => (0 : L.E))).toRingHom

variable (I)

abbrev TermAt (r : ℕ) := Term (I.D (2*r)).E Input

def assignment (r q : ℕ) (p : Input) : (I.D (2*r)).E :=
  (I.W (2*r)).pt p.2.2.1 (pair (X := S.P) I.z (2*r) (slot 0 ((q,p.1,p.2.1),p.2.2.2)))

def letters (r q : ℕ) (b : Bool) (j : ℕ) : S.P.E := I.z (2*r,q,b,j)

variable {I}

def realize (r q : ℕ) (t : TermAt I r) : L.E :=
  L.middle r (Term.eval (RingHom.id _) (assignment I r q) t)

def Recipe (s r : ℕ) (f : ℕ → L.E) (a : L.E) : Prop :=
  (∃ t : TermAt I r, ∀ q, L.realize r q t = f q) ∧
  ∀ q, Linked (L.source s r) (L.target s r) (f q) a

namespace Recipe

variable {L} {s r : ℕ} {f g : ℕ → L.E} {a b : L.E}

theorem add (h : L.Recipe s r f a) (h' : L.Recipe s r g b) :
    L.Recipe s r (fun q => f q + g q) (a+b) := by
  obtain ⟨⟨t,ht⟩,hc⟩ := h
  obtain ⟨⟨u,hu⟩,hd⟩ := h'
  refine ⟨⟨t+u,fun q => ?_⟩,fun q => (hc q).add (hd q)⟩
  dsimp only
  rw [← ht,← hu,realize,Term.eval_add,map_add]
  rfl

theorem mul (h : L.Recipe s r f a) (h' : L.Recipe s r g b) :
    L.Recipe s r (fun q => f q * g q) (a*b) := by
  obtain ⟨⟨t,ht⟩,hc⟩ := h
  obtain ⟨⟨u,hu⟩,hd⟩ := h'
  refine ⟨⟨t*u,fun q => ?_⟩,fun q => (hc q).mul (hd q)⟩
  dsimp only
  rw [← ht,← hu,realize,Term.eval_mul,map_mul]
  rfl

theorem const (hr : s ≤ r) (ha : a ∈ L.ground s) : L.Recipe s r (fun _ => a) a := by
  have he : a ∈ L.ground r := L.band_mono (by omega) (by omega) ha
  obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp he
  refine ⟨⟨Term.param x,fun _ => hx⟩,fun _ => ?_⟩
  obtain ⟨y,hy⟩ := RingHom.mem_fieldRange.mp ha
  rw [← hy]
  exact linked_coeff (L.middle s) (L.middle s) (L.family s r) (fun _ => 0) _

theorem letter {i : ℤ} (hi : i ∈ fringe s r r) (b : Bool) (j : ℕ) (c : Bool) :
    L.Recipe s r (fun q => L.fresh (2*r) i ((q,b,j),c)) 0 := by
  obtain ⟨hl,hu,ho⟩ := hi
  refine ⟨⟨Term.var (b,j,(i+r).toNat,c),fun q => ?_⟩,fun q => ?_⟩
  · rw [realize,Term.eval_var]
    change L.interval _ _ ((I.W (2*r)).pt (i+r).toNat _) = _
    rw [L.interval_pt _ _ _ (by omega),show -(r:ℤ)+↑(i+r).toNat = i by omega]
    rfl
  · exact linked_letter (L.middle s) (L.middle s) (L.family s r) (fun _ => 0)
      (⟨i,hl,hu,ho⟩,((q,b,j),c))

end Recipe

theorem fresh_reflection (r q : ℕ) (b : Bool) (j : ℕ) (i : ℤ) (c : Bool) :
    L.fresh (2*r) i ((q,b,j),c) =
      L.pt i (if c then S.P.θ (letters I r q b j) else letters I r q b j) := by
  cases c <;> simp [fresh,slot,pair,letters,Piece.reflect_val]


theorem reflection_power (i n : ℤ) :
    ∃ (m : ℤ) (c : Bool), ∀ x : S.P.E, L.pt i ((S.P.θ ^ n) x) =
      ad (L.c^m) (L.pt i (if c then S.P.θ x else x)) := by
  refine ⟨n/2,decide (n%2 = 1),fun x => ?_⟩
  let f (j : ℤ) := L.pt i ((S.P.θ ^ j) x)
  have he (j : ℤ) : ad L.c (f j) = f (j+2) := by
    unfold f
    rw [add_comm j,zpow_add,AlgEquiv.mul_apply,zpow_two,AlgEquiv.mul_apply,S.P.theta_sq]
    rw [← L.c_point i]
    exact (ad_map (L.pt i) _ _).symm
  have hh := Initial.ad_zpow_shift he (n/2) (n%2)
  rw [show n%2 + 2*(n/2) = n by omega] at hh
  change f n = _
  rw [← hh]
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h | h <;> simp [f,h]

theorem power_recipe {s r : ℕ} (hr : s ≤ r) {i : ℤ} (hi : i ∈ fringe s r r)
    (b : Bool) (j : ℕ) (n : ℤ) :
    L.Recipe s r (fun q => L.pt i ((S.P.θ ^ n) (letters I r q b j))) 0 := by
  obtain ⟨m,c,h⟩ := L.reflection_power i n
  have ha (m : ℤ) : (↑(L.c^m) : L.E) ∈ L.ground s := by
    rw [Units.val_zpow_eq_zpow_val]
    exact (L.ground s).zpow_mem (L.c_band _ _) _
  have hx := ((Recipe.const hr (ha m)).mul (Recipe.letter hi b j c)).mul
    (Recipe.const hr (ha (-m)))
  simp only [mul_zero,zero_mul,zpow_neg,L.fresh_reflection] at hx
  simpa only [h,ad_apply] using hx

theorem recipe_rank {s r m n : ℕ} (hr : s ≤ r)
    (M : Fin m → Fin n → TermAt I r) (P : Fin m → Fin n → L.E)
    (hs : ∀ i j, P i j ∈ L.ground s) (hp : RowSurjective P)
    (hl : ∀ q i j, Linked (L.source s r) (L.target s r) (L.realize r q (M i j)) (P i j))
    (q : ℕ) :
    RowSurjective (fun i j => Term.eval (RingHom.id _) (assignment I r q) (M i j)) := by
  apply RowSurjective.pull (L.middle r).toRingHom
  exact RowSurjective.specialize (L.centered_bands hr).inverts (L.middle s).toRingHom
    (linked_coeff (L.middle s) (L.middle s) (L.family s r) (fun _ => 0)) (hl q) hs hp

end Limits
end
end FreeCenter
