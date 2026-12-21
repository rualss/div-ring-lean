module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Finiteness.Finsupp

/-! Finite codimensions and nested subspaces for the index of
`lem:density`, lines 1279–1284. No finite-dimensional hypothesis
on the ambient vector space or the subspaces is used. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

namespace RelativeIndex

open Module

variable {F : Type*} [DivisionRing F] {V : Type*} [AddCommGroup V] [Module F V]
  {P Q B M : Submodule F V}

/-- The denominator of P / (P ∩ Q), viewed inside P. -/
abbrev cut (P Q : Submodule F V) := Q.comap P.subtype

def Cofinite (P Q : Submodule F V) : Prop := Module.Finite F (P ⧸ cut P Q)

def dim (P Q : Submodule F V) : ℕ := finrank F (P ⧸ cut P Q)

theorem cut_inf (P Q : Submodule F V) : cut P (P ⊓ Q) = cut P Q := by
  ext x
  exact ⟨fun h => h.2,fun h => ⟨x.prop,h⟩⟩

theorem included (h : P ≤ Q) : Cofinite P Q ∧ dim P Q = 0 := by
  have he : cut P Q = ⊤ := top_unique fun a _ => h a.prop
  rw [Cofinite,dim,he]
  exact ⟨inferInstance,finrank_zero_of_subsingleton⟩

theorem Cofinite.left (h : Cofinite P Q) (hl : B ≤ P) : Cofinite B Q := by
  let f := (cut B Q).mapQ (cut P Q) (Submodule.inclusion hl) (fun _ hx => hx)
  have := show Module.Finite F (P ⧸ cut P Q) from h
  apply Module.Finite.of_injective f
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (p := cut P Q) (Submodule.inclusion hl a) = 0 at hx
  rw [Submodule.Quotient.mk_eq_zero] at hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

theorem Cofinite.inf (h : Cofinite P Q) : Cofinite P (P ⊓ Q) := by
  rwa [Cofinite,cut_inf]

theorem Cofinite.right (h : Cofinite P Q) (hr : Q ≤ B) : Cofinite P B := by
  let f := (cut P Q).mapQ (cut P B) LinearMap.id (fun _ hx => hr hx)
  have := show Module.Finite F (P ⧸ cut P Q) from h
  apply Module.Finite.of_surjective f
  intro x
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk a,rfl⟩

/-- Composition of two finite-codimension inclusions. -/
theorem nested (hm : M ≤ B) (hb : B ≤ P) (h₁ : Cofinite P B) (h₂ : Cofinite B M) :
    Cofinite P M ∧ dim P B + dim B M = dim P M := by
  let X := cut P M
  let Y := cut P B
  let Z := Y.map X.mkQ
  let f := X.mkQ.comp (Submodule.inclusion hb)
  have hk : f.ker = cut B M := by
    ext x
    rw [LinearMap.mem_ker,show f = _ from rfl,LinearMap.comp_apply,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rfl
  have hr : f.range = Z := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨_,(show Submodule.inclusion hb a ∈ Y from a.prop),rfl⟩
    rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  let e : (B ⧸ cut B M) ≃ₗ[F] Z := ((Submodule.quotEquivOfEq _ _ hk.symm).trans
    f.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ hr)
  let d : ((P ⧸ X) ⧸ Z) ≃ₗ[F] P ⧸ Y :=
    Submodule.quotientQuotientEquivQuotient X Y (fun _ hx => hm hx)
  have : Module.Finite F (P ⧸ Y) := h₁
  have : Module.Finite F (B ⧸ cut B M) := h₂
  have : Module.Finite F Z := Module.Finite.equiv e
  have : Module.Finite F ((P ⧸ X) ⧸ Z) := Module.Finite.equiv d.symm
  have : Module.Finite F (P ⧸ X) := Module.Finite.of_submodule_quotient Z
  refine ⟨this,?_⟩
  exact (congrArg₂ (· + ·) d.finrank_eq.symm e.finrank_eq).trans Z.finrank_quotient_add_finrank


/-- The order P,Q means codim(P ∩ Q in P) minus codim(P ∩ Q in Q). -/
structure Index (P Q : Submodule F V) (n : ℤ) : Prop where
  left : Cofinite P Q
  right : Cofinite Q P
  value : n = (dim P Q : ℤ) - dim Q P

theorem Cofinite.inter (h : Cofinite P Q) (h' : Cofinite P B) :
    Cofinite P (Q ⊓ B) := by
  have hh := h'.left (show P ⊓ Q ≤ P from inf_le_left)
  have he := (nested inf_le_left inf_le_left h.inf hh.inf).1
  exact he.right (by rw [inf_assoc]; exact inf_le_right)

theorem Cofinite.step (h : Cofinite P Q) (h' : Cofinite Q B) :
    Cofinite P B := by
  have hh := h'.left (show P ⊓ Q ≤ Q from inf_le_right)
  exact (nested inf_le_left inf_le_left h.inf hh.inf).1.right inf_le_right

/-- Both dimensions can be taken to any smaller common subspace
with finite codimension. The extra dimensions cancel. -/
theorem smaller (h : M ≤ P ⊓ Q) (hp : Cofinite P M) (hq : Cofinite Q M) :
    (dim P Q : ℤ) - dim Q P = (dim P M : ℤ) - dim Q M := by
  have hh := hp.left (show P ⊓ Q ≤ P from inf_le_left)
  have h₁ := (nested h inf_le_left (hp.right h) hh).2
  have h₂ := (nested h inf_le_right (hq.right h) hh).2
  have hx : dim P (P ⊓ Q) = dim P Q := by rw [dim,dim,cut_inf]
  have hy : dim Q (P ⊓ Q) = dim Q P := by rw [inf_comm,dim,dim,cut_inf]
  omega

namespace Index

variable {i j : ℤ}

theorem symm (h : Index P Q i) : Index Q P (-i) :=
  ⟨h.right,h.left,by rw [h.value,neg_sub]⟩

theorem self (P : Submodule F V) : Index P P 0 :=
  ⟨(included le_rfl).1,(included le_rfl).1,(sub_self _).symm⟩

theorem add (h : Index P Q i) (h' : Index Q B j) : Index P B (i+j) := by
  have hp := h.left.step h'.left
  have hb := h'.right.step h.right
  let U := (P ⊓ Q) ⊓ B
  have hp' : Cofinite P U := h.left.inf.inter hp
  have hq : Cofinite Q U := (h.right.inter (included le_rfl).1).inter h'.left
  have hb' : Cofinite B U := (hb.inter h'.right).inter (included le_rfl).1
  have h₁ : U ≤ P ⊓ Q := inf_le_left
  have h₂ : U ≤ Q ⊓ B := le_inf (h₁.trans inf_le_right) inf_le_right
  have h₃ : U ≤ P ⊓ B := le_inf (h₁.trans inf_le_left) inf_le_right
  refine ⟨hp,hb,?_⟩
  rw [h.value,h'.value,smaller h₁ hp' hq,smaller h₂ hq hb',smaller h₃ hp' hb']
  omega

end Index

/-- Naturality under an ambient linear equivalence. -/
def carry (P Q : Submodule F V) (e : V ≃ₗ[F] V) :
    (P ⧸ cut P Q) ≃ₗ[F] ((P.map e.toLinearMap) ⧸ cut (P.map e.toLinearMap) (Q.map e.toLinearMap)) := by
  let d := e.submoduleMap P
  have he (x : P) : d x ∈ cut (P.map e.toLinearMap) (Q.map e.toLinearMap) ↔ x ∈ cut P Q := by
    change e x.val ∈ Q.map e.toLinearMap ↔ x.val ∈ Q
    constructor
    · rintro ⟨y,hy,hy'⟩
      exact e.injective hy' ▸ hy
    intro hx
    exact ⟨x,hx,rfl⟩
  let f := (cut P Q).mapQ (cut (P.map e.toLinearMap) (Q.map e.toLinearMap))
    d.toLinearMap (fun x hx => (he x).mpr hx)
  apply LinearEquiv.ofBijective f
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((he a).mp
      ((Submodule.Quotient.mk_eq_zero _).mp hx))
  · intro y
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨b,rfl⟩ := d.surjective a
    exact ⟨Submodule.Quotient.mk b,rfl⟩

theorem Index.map {i : ℤ} (h : Index P Q i) (e : V ≃ₗ[F] V) :
    Index (P.map e.toLinearMap) (Q.map e.toLinearMap) i := by
  have : Module.Finite F (P ⧸ cut P Q) := h.left
  have : Module.Finite F (Q ⧸ cut Q P) := h.right
  refine ⟨Module.Finite.equiv (carry P Q e),Module.Finite.equiv (carry Q P e),?_⟩
  rw [h.value]
  unfold dim
  rw [(carry P Q e).finrank_eq,(carry Q P e).finrank_eq]

end RelativeIndex
end
end FreeCenter
