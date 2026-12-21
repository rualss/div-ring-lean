module

public import FreeCenter.Intervals.Quadratic

/-! A graded interval with its specified even division ring, odd unit and
reflection, for `con:segments` and `prop:limit`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

section Maps

variable {k A B D : Type*} [Field k] [DivisionRing A] [DivisionRing B] [DivisionRing D]
  [Algebra k A] [Algebra k B] [Algebra k D]

def umap (f : A →ₐ[k] B) : Aˣ →* Bˣ := Units.map f.toRingHom.toMonoidHom

@[simp] theorem umap_val (f : A →ₐ[k] B) (a : Aˣ) : (umap f a : B) = f a := rfl
@[simp] theorem umap_comp (g : B →ₐ[k] D) (f : A →ₐ[k] B) (a : Aˣ) :
    umap (g.comp f) a = umap g (umap f a) := rfl

theorem umap_injective (f : A →ₐ[k] B) : Function.Injective (umap f) :=
  fun _ _ he => Units.ext (f.toRingHom.injective (congrArg Units.val he))

theorem umap_conj (f : A →ₐ[k] B) (s t : Aˣ) :
    umap f (MulAut.conj s t) = MulAut.conj (umap f s) (umap f t) := by
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, MulAut.conj_apply]

theorem umap_range_iff {i : A →ₐ[k] D} {u : Dˣ} :
    (u : D) ∈ i.toRingHom.fieldRange ↔ ∃ a : Aˣ, umap i a = u := by
  constructor
  · intro hm
    obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp hm
    have hz : x ≠ 0 := fun h => u.ne_zero (hx.symm.trans (h ▸ map_zero _))
    exact ⟨Units.mk0 x hz,Units.ext hx⟩
  · rintro ⟨x,rfl⟩
    exact RingHom.mem_fieldRange.mpr ⟨_,rfl⟩

theorem factor_alg (i : A →ₐ[k] D) (j : B →ₐ[k] D)
    (h : ∀ b, j b ∈ i.toRingHom.fieldRange) : ∃ f : B →ₐ[k] A, i.comp f = j := by
  choose f hf using fun b => RingHom.mem_fieldRange.mp (h b)
  change ∀ b, i (f b) = j b at hf
  have hi : Function.Injective i := i.toRingHom.injective
  exact ⟨{ toFun := f
           map_zero' := hi (by rw [hf,map_zero,map_zero])
           map_one' := hi (by rw [hf,map_one,map_one])
           map_add' := fun a b => hi (by rw [hf,map_add,map_add,hf,hf])
           map_mul' := fun a b => hi (by rw [hf,map_mul,map_mul,hf,hf])
           commutes' := fun c => hi (by rw [hf,i.commutes,j.commutes]) },
    AlgHom.ext hf⟩

theorem range_self (f : A →ₐ[k] B) (a : A) : f a ∈ f.toRingHom.fieldRange :=
  RingHom.mem_fieldRange.mpr ⟨_,rfl⟩

end Maps

/-- A model of E_I ⊕ E_I s_I with fixed scalar field and explicit
inclusion of E_I. All the maps over k have central scalars. -/
structure Piece (k : Type v) [Field k] where
  E : Type u
  [ringE : DivisionRing E]
  [algE : Algebra k E]
  D : Type u
  [ringD : DivisionRing D]
  [algD : Algebra k D]
  inc : E →ₐ[k] D
  G : Grading D
  even : inc.toRingHom.fieldRange = G.even
  s : Dˣ
  odd : G.Odd s

attribute [instance] Piece.ringE Piece.algE Piece.ringD Piece.algD

namespace Piece

variable {k : Type v} [Field k] (P : Piece.{u} k)

theorem isEven (a : P.E) : P.G.Even (P.inc a) := by
  rw [← Grading.mem_even, ← P.even]
  exact range_self _ _

theorem scalars (a : k) : P.G.Even (algebraMap k P.D a) := by
  rw [← P.inc.commutes]
  exact P.isEven _

theorem injective : Function.Injective P.inc := P.inc.toRingHom.injective

theorem pull {x : P.D} (h : P.G.Even x) : ∃ a, P.inc a = x :=
  RingHom.mem_fieldRange.mp (P.even.symm ▸ (show x ∈ P.G.even from h))

theorem unit_pull {x : P.Dˣ} (h : P.G.Even x) : ∃ a, umap P.inc a = x :=
  umap_range_iff.mp (P.even.symm ▸ (show (x : P.D) ∈ P.G.even from h))

theorem odd_inv : P.G.Odd (↑P.s⁻¹ : P.D) := by
  rw [Units.val_inv_eq_inv_val]
  exact P.odd.inv

theorem square_even : P.G.Even ((↑(P.s^2) : P.D)) := by
  rw [pow_two,Units.val_mul]
  exact P.odd.mul P.odd

def c : P.Eˣ := (P.unit_pull P.square_even).choose

@[simp] theorem inc_c : umap P.inc P.c = P.s^2 := (P.unit_pull P.square_even).choose_spec
theorem square : P.inc P.c = (P.s : P.D)*P.s := by
  rw [← umap_val, P.inc_c, pow_two, Units.val_mul]

/-- Reflection on the even part. -/
theorem reflect_exists : ∃ θ : P.E ≃ₐ[k] P.E, ∀ a, P.inc (θ a) = ad P.s (P.inc a) := by
  obtain ⟨f,hf⟩ := factor_alg P.inc ((adAlg k P.s).comp P.inc)
    (fun a => P.even.symm ▸ (show ad P.s (P.inc a) ∈ P.G.even from P.odd.conj_even (P.isEven _)))
  have he (x) : P.inc (f x) = ad P.s (P.inc x) := DFunLike.congr_fun hf x
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨a,ha⟩ := P.pull (P.odd_inv.conj_even (P.isEven x))
    exact ⟨a,P.injective (by rw [he,ha,← ad_mul,mul_inv_cancel,ad_one])⟩
  exact ⟨AlgEquiv.ofBijective f ⟨f.toRingHom.injective,hs⟩, he⟩

def θ := P.reflect_exists.choose

theorem inc_theta (a : P.E) : P.inc (P.θ a) = ad P.s (P.inc a) :=
  P.reflect_exists.choose_spec a

theorem inc_symm (a : P.E) : P.inc (P.θ.symm a) = ad P.s⁻¹ (P.inc a) := by
  apply (ad P.s).injective
  rw [← P.inc_theta, AlgEquiv.apply_symm_apply, ← ad_mul, mul_inv_cancel, ad_one]

theorem theta_sq (a : P.E) : P.θ (P.θ a) = ad P.c a := by
  apply P.injective
  rw [P.inc_theta,P.inc_theta,← ad_mul,ad_map,← pow_two]
  exact congrArg (fun u => ad u (P.inc a)) P.inc_c.symm

def reflect := umap P.θ.toAlgHom
def inverse := umap P.θ.symm.toAlgHom

theorem reflect_val (a : P.Eˣ) : (P.reflect a : P.E) = P.θ a := rfl
theorem inverse_val (a : P.Eˣ) : (P.inverse a : P.E) = P.θ.symm a := rfl
@[simp] theorem reflect_inverse (a : P.Eˣ) : P.reflect (P.inverse a) = a :=
  Units.ext (P.θ.apply_symm_apply _)
@[simp] theorem inverse_reflect (a : P.Eˣ) : P.inverse (P.reflect a) = a :=
  Units.ext (P.θ.symm_apply_apply _)
theorem inc_reflect (a : P.Eˣ) :
    umap P.inc (P.reflect a) = MulAut.conj P.s (umap P.inc a) :=
  Units.ext (P.inc_theta _)
theorem inc_inverse (a : P.Eˣ) :
    umap P.inc (P.inverse a) = MulAut.conj P.s⁻¹ (umap P.inc a) :=
  Units.ext (P.inc_symm _)
theorem reflect_sq (a : P.Eˣ) : P.reflect (P.reflect a) = MulAut.conj P.c a :=
  Units.ext (P.theta_sq _)
@[simp] theorem reflect_c : P.reflect P.c = P.c := by
  apply umap_injective P.inc
  rw [P.inc_reflect, P.inc_c]
  exact ((Commute.refl P.s).pow_right 2).mul_inv_cancel

theorem decomposition (z : P.D) : ∃! p : P.E × P.E, P.inc p.1 + P.inc p.2 * P.s = z := by
  have ho := P.G.odd_decomposition P.odd P.s.ne_zero z
  obtain ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,hz,hu⟩ := ho
  obtain ⟨x,hx⟩ := P.pull ha
  obtain ⟨y,hy⟩ := P.pull hb
  change a + b * (P.s : P.D) = z at hz
  refine ⟨(x,y),by simpa only [hx,hy] using hz,?_⟩
  rintro ⟨u,v⟩ he
  have hh := hu (⟨P.inc u,P.isEven _⟩,⟨P.inc v,P.isEven _⟩) he
  exact Prod.ext (P.injective ((congrArg (fun p => p.1.val) hh).trans hx.symm))
    (P.injective ((congrArg (fun p => p.2.val) hh).trans hy.symm))

end Piece
end
end FreeCenter
