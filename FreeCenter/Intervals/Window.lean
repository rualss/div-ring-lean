module

public import FreeCenter.Intervals.Edge

/-! Point embeddings in a normalized interval [0,n]. The formula
`reflpt` from `con:segments` and the images under the two inclusions
are maintained at every induction step. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

/-- Point maps are used only between zero and n, inclusive.
Outside this range their value is immaterial. -/
structure Window {k : Type v} [Field k] (X P : Piece.{u} k) (n : ℕ) where
  pt : ℕ → X.E →ₐ[k] P.E
  square : ∀ j, umap (pt j) X.c = P.c
  reflpt : ∀ j, j ≤ n → ∀ x, P.θ (pt j x) = pt (n-j) (X.θ x)

namespace Window

variable {k : Type v} [Field k] {X M P Q : Piece.{u} k} {n : ℕ}

def zero (X : Piece.{u} k) : Window X X 0 where
  pt _ := AlgHom.id _ _
  square _ := rfl
  reflpt _ _ _ := rfl

variable (A : Window X M n) (B : Window X P (n+1)) (e : M.Edge P)

/-- Positions in the two copies of [0,n] inside [0,n+1]. -/
structure Faces : Prop where
  left : ∀ j, j ≤ n → ∀ a, e.left (A.pt j a) = B.pt j a
  right : ∀ j, j ≤ n → ∀ a, e.right (A.pt j a) = B.pt (j+1) a

variable {A B e}

theorem reflect (W : Window X P n) (j : ℕ) (hj : j ≤ n) (x : X.Eˣ) :
    P.reflect (umap (W.pt j) x) = umap (W.pt (n-j)) (X.reflect x) :=
  Units.ext (W.reflpt j hj _)

theorem invpt (W : Window X P n) (j : ℕ) (hj : j ≤ n) (x : X.E) :
    P.θ.symm (W.pt j x) = W.pt (n-j) (X.θ.symm x) := by
  apply P.θ.injective
  rw [AlgEquiv.apply_symm_apply,W.reflpt _ (by omega),AlgEquiv.apply_symm_apply,
    Nat.sub_sub_self hj]

theorem Faces.left_unit (h : A.Faces B e) (j) (hj : j ≤ n) (x : X.Eˣ) :
    umap e.left (umap (A.pt j) x) = umap (B.pt j) x := Units.ext (h.left j hj _)
theorem Faces.right_unit (h : A.Faces B e) (j) (hj : j ≤ n) (x : X.Eˣ) :
    umap e.right (umap (A.pt j) x) = umap (B.pt (j+1)) x := Units.ext (h.right j hj _)

variable (W : Window X P n) (f : P.Edge Q)

def Agree : Prop := ∀ j, j < n → ∀ x,
  f.left (W.pt (j+1) x) = f.right (W.pt j x)

def newPoint (j : ℕ) : X.E →ₐ[k] Q.E :=
  if j = 0 then f.left.comp (W.pt 0) else f.right.comp (W.pt (j-1))

theorem new_right (j : ℕ) (x : X.E) : W.newPoint f (j+1) x = f.right (W.pt j x) := by
  simp [newPoint]

theorem new_left (hw : W.Agree f) (j : ℕ) (hj : j ≤ n) (x : X.E) :
    W.newPoint f j x = f.left (W.pt j x) := by
  cases j with
  | zero => rfl
  | succ j => rw [new_right, hw j hj]

def grow (hw : W.Agree f) : Window X Q (n+1) where
  pt := W.newPoint f
  square j := by
    unfold newPoint
    split
    · rw [umap_comp,W.square,f.square]
    · rw [umap_comp,W.square,f.right_square]
  reflpt j hj x := by
    by_cases h : j ≤ n
    · rw [W.new_left f hw _ h, f.theta_left,W.reflpt _ h,
        show n+1-j=n-j+1 by omega, W.new_right]
    · obtain rfl : j = n+1 := by omega
      rw [W.new_right,f.theta_right,W.reflpt _ le_rfl,Nat.sub_self,Nat.sub_self,
        W.new_left f hw _ (Nat.zero_le _)]

theorem grow_faces (hw : W.Agree f) : W.Faces (W.grow f hw) f :=
  ⟨fun j hj x => (W.new_left f hw j hj x).symm,fun j _ x => (W.new_right f j x).symm⟩

variable {f} {g : M.Arrow Q} {Z : Window X Q (n+2)}

theorem Faces.agree (he : A.Faces B e) (hc : e.Compatible f g) : B.Agree f := by
  intro j hj x
  rw [← he.right j (by omega),← he.left j (by omega), hc.square]

theorem Faces.middle (he : A.Faces B e) (hf : B.Faces Z f)
    (hc : e.Compatible f g) (j : ℕ) (hj : j ≤ n) (x : X.E) :
    g.e (A.pt j x) = Z.pt (j+1) x := by
  rw [← hc, he.right _ hj, hf.left j.succ (by omega)]

theorem Faces.middle_unit (he : A.Faces B e) (hf : B.Faces Z f)
    (hc : e.Compatible f g) (j : ℕ) (hj : j ≤ n) (x : X.Eˣ) :
    umap g.e (umap (A.pt j) x) = umap (Z.pt (j+1)) x :=
  Units.ext (he.middle hf hc _ hj _)

def one (e : X.Edge P) : Window X P 1 :=
  (zero X).grow e (by intro j hj; omega)

theorem one_faces (e : X.Edge P) : (zero X).Faces (one e) e :=
  (zero X).grow_faces e _

end Window
end
end FreeCenter
