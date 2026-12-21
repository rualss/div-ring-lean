module

public import FreeCenter.Intervals.Window
public import FreeCenter.Intervals.Step

/-! The two boundary terms and the interior part of a difference
equation, as in `lem:diff`, lines 700–716. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


/-- Order d+1, so that both ends are present even when there are no
interior terms. -/
structure Difference (A : Type*) [DivisionRing A] where
  d : ℕ
  p : Fin (d+2) → A
  q : A
  first : p 0 ≠ 0
  last : p (Fin.last (d+1)) ≠ 0

namespace Difference

variable {A D : Type*} [DivisionRing A] [DivisionRing D]

instance [Countable A] : Countable (Difference A) := by
  let f (r : Difference A) : Σ d : ℕ, (Fin (d+2) → A) × A := ⟨r.d,r.p,r.q⟩
  apply Function.Injective.countable (f := f)
  rintro ⟨d,p,q,h,l⟩ ⟨d',p',q',h',l'⟩ he
  cases he
  rfl

variable (r : Difference A)

def start : Aˣ := Units.mk0 _ r.first
def finish : Aˣ := Units.mk0 _ r.last

/-- The order bound at interval length n+2. -/
abbrev On (A : Type*) [DivisionRing A] (n : ℕ) := {r : Difference A // r.d ≤ n}

def Holds (f : A →+* D) (x : Fin (r.d+2) → Dˣ) : Prop :=
  ∑ j, f (r.p j) * (x j : D) = f r.q

/-- Isolate the last unknown, taking account of the multiplication
order and a possibly empty sum. -/
theorem ends (f : A →+* D) (x : Fin (r.d+2) → Dˣ) (l h : Dˣ) (e b : Aˣ) (u : Fin r.d → Aˣ)
    (hx : (x 0 : D) = (l : D) * f e)
    (hy : (x (Fin.last (r.d+1)) : D) = f b * (h : D))
    (hu : ∀ j, (x j.castSucc.succ : D) = f (u j))
    (he : (h : D) = f (↑(-(r.finish*b)⁻¹ * r.start) : A) * l * f e +
      f ((↑(r.finish*b)⁻¹ : A) * (r.q - ∑ j, r.p j.castSucc.succ * u j))) :
    r.Holds f x := by
  let a := r.finish*b
  let m := ∑ j, r.p j.castSucc.succ * (u j : A)
  have he' : (h : D) = -(f a)⁻¹ * f (r.p 0) * l * f e + (f a)⁻¹ * (f r.q - f m) := by
    rw [he,Units.val_mul,Units.val_neg,Units.val_inv_eq_inv_val,
      map_mul,map_mul,map_neg,map_inv₀,map_sub]
    rfl
  have hn : f a ≠ 0 := (map_ne_zero_iff f f.injective).mpr a.ne_zero
  have ht : f a * (h : D) = -(f (r.p 0) * ((l : D)*f e)) + (f r.q-f m) := by
    rw [he',mul_add,neg_mul,neg_mul,neg_mul,mul_neg,
      mul_inv_cancel_left₀ hn]
    simp only [mul_assoc, mul_inv_cancel_left₀ hn]
  have hb : f (r.p (Fin.last (r.d+1))) * (f b * (h : D)) = f a * h := by
    rw [← mul_assoc,← map_mul]
    rfl
  rw [Holds, Fin.sum_univ_succ, Fin.sum_univ_castSucc,Fin.succ_last,hx,hy,hb,ht]
  have hm : (∑ j : Fin r.d, f (r.p j.castSucc.succ) * (x j.castSucc.succ : D)) = f m := by
    simp only [m, hu, map_sum, map_mul]
  rw [hm]
  abel

section Window

variable {k : Type v} [Field k] {X M P Q : Piece.{u} k} {n : ℕ}

variable (A : Window X M n) (r : Difference M.E) (l h : X.Eˣ)

/-- The factors e and f of g₀ and gₘ, and the fully interior products. -/
def e0 := umap (A.pt (n-r.d)) (X.reflect h)
def fm := umap (A.pt r.d) l
def inner (j : Fin r.d) :=
  umap (A.pt j.val) l * umap (A.pt (n-r.d+j.val+1)) (X.reflect h)

/-- The three row coefficients of line 713, all in the middle. -/
def leftCoeff := -(r.finish * fm A r l)⁻¹ * r.start
def rightCoeff := e0 A r h
def constant := (↑(r.finish * fm A r l)⁻¹ : M.E) *
  (r.q - ∑ j : Fin r.d, r.p j.castSucc.succ * (inner A r l h j : M.E))

variable (Z : Window X Q (n+2))

/-- The product with factors at b and n+2−m+b, with m=d+1. -/
def product (d : ℕ) (j : Fin (d+2)) : Q.Eˣ :=
  umap (Z.pt j.val) l * umap (Z.pt (n-d+1+j.val)) (X.reflect h)

variable {A Z} {B : Window X P (n+1)} {e : M.Edge P} {f : P.Edge Q} {g : M.Arrow Q}

/-- A prescribed row solves the original equation for the entire
tuple of translated products. No condition on the interior coefficients
is used. -/
theorem solve (he : A.Faces B e) (hf : B.Faces Z f) (hc : e.Compatible f g)
    (hr : r.d ≤ n)
    (row : Q.θ (Z.pt 0 h) = g.e (leftCoeff A r l) * Z.pt 0 l * g.e (rightCoeff A r h) +
      g.e (constant A r l h)) :
    r.Holds g.e.toRingHom (product l h Z r.d) := by
  apply r.ends g.e.toRingHom _ (umap (Z.pt 0) l) (umap (Z.pt (n+2)) (X.reflect h))
    (e0 A r h) (fm A r l) (inner A r l h)
  · change (↑(umap (Z.pt 0) l * umap (Z.pt (n-r.d+1+0)) (X.reflect h)) : Q.E) =
      _ * g.e (e0 A r h)
    rw [Units.val_mul, e0, ← umap_val g.e, he.middle_unit hf hc _ (by omega), add_zero]
  · unfold product fm
    rw [Units.val_mul, Fin.val_last, show n-r.d+1+(r.d+1) = n+2 by omega,
      AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,← umap_val g.e,
      he.middle_unit hf hc _ hr]
  · intro j
    rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,← umap_val g.e]
    unfold inner product
    rw [map_mul,he.middle_unit hf hc _ (by omega),he.middle_unit hf hc _ (by omega),
      Fin.val_succ,Fin.val_castSucc,show n-r.d+1+(j.val+1)=n-r.d+j.val+1+1 by omega]
  · rw [Window.reflpt _ _ (by omega),Nat.sub_zero] at row
    exact row

end Window

end Difference
end
end FreeCenter
