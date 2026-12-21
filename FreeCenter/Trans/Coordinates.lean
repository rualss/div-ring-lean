module

public import FreeCenter.Results

/-! Right Δ-independence, Jacobson density and left E-coordinates
for Step 1 of `prop:trans`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Trans


abbrev Col (n : ℕ) := Fin n × Bool

def idx (n : ℕ) : Fin (n*2) ≃ Col n := Fintype.equivOfCardEq (by simp [Col])

def flip (b : Bool) : Bool ≃ Bool :=
  if b then ⟨not,not,Bool.not_not,Bool.not_not⟩ else Equiv.refl _

def order (b : Bool) (n) : Fin (n*2) ≃ Col n :=
  (idx n).trans ((Equiv.refl _).prodCongr (flip b))

theorem interpolate {K V J : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {x : J → V} (hx : LinearIndependent K x) (y : J → V) :
    ∃ f : V →ₗ[K] V, ∀ i, f (x i) = y i := by
  let B := Module.Basis.span hx
  obtain ⟨f,hf⟩ := (B.constr ℕ y).exists_extend
  refine ⟨f,fun i => ?_⟩
  have he := LinearMap.congr_fun hf (B i)
  rwa [LinearMap.comp_apply,Submodule.subtype_apply,show (↑(B i) : V) = x i from
    Module.Basis.coe_span_apply hx i,Module.Basis.constr_basis] at he

end Trans

namespace Twins
variable {k : Type v} [Field k] (T : Twins.{u} k)

open FreeCenter.Trans

variable {n : ℕ}

theorem interpolate_R {J : Type*} [Finite J] {X : J → T.A}
    (hx : LinearIndependent T.Δᵐᵒᵖ X) (Y : J → T.A) :
    ∃ r : T.R, ∀ j, r • X j = Y j := by
  obtain ⟨f,hf⟩ := interpolate hx Y
  let g : Module.End (Module.End T.R T.A) T.A :=
    { f.toAddMonoidHom with
      map_smul' := by
        intro u x
        obtain ⟨d,rfl⟩ := T.endomorphisms.surjective u
        exact f.map_smul d x }
  have h := Set.finite_range X
  obtain ⟨r,hr⟩ := jacobson_density (R := T.R) g h.toFinset
  exact ⟨r,fun j => (hr (X j) (h.mem_toFinset.mpr ⟨j,rfl⟩)).symm.trans (hf j)⟩

def encode : (Fin n → T.A) ≃+ (Col n → T.E) where
  toFun X p := if p.2 then (T.coords.symm (X p.1)).2 else (T.coords.symm (X p.1)).1
  invFun Y i := T.coords (Y (i,false),Y (i,true))
  left_inv X := by ext i; simp
  right_inv Y := by funext ⟨i,b⟩; cases b <;> simp
  map_add' X Z := by funext ⟨i,b⟩; cases b <;> simp

def vector (b : Bool) (X : Fin n → T.A) (j : Fin (n*2)) := T.encode X (order b n j)

def rows (b : Bool) (X : Fin n → T.A) : T.R →+ (Fin (n*2) → T.E) where
  toFun r := T.vector b (r • X)
  map_zero' := by funext j; simp [vector]
  map_add' a d := by funext j; simp [vector,add_smul]

theorem rows_scale (b : Bool) (X : Fin n → T.A) (a : T.E) (r : T.R) :
    T.rows b X (T.i a * r) = a • T.rows b X r := by
  have he (Y : Fin n → T.A) (j : Col n) : T.encode (T.i a • Y) j = a*T.encode Y j := by
    obtain ⟨i,c⟩ := j
    obtain ⟨⟨u,v⟩,h⟩ := T.coords.surjective (Y i)
    cases c <;> simp [encode,T.smul_E,← h,T.scalar_coords]
  funext j
  change T.vector b ((T.i a*r) • X) j = a * T.vector b (r • X) j
  rw [mul_smul]
  exact he _ _

theorem rows_smul (b : Bool) (X : Fin n → T.A) (r : T.R) (j) :
    T.rows b X r j = T.vector b (r • X) j := rfl

theorem vector_shift (b : Bool) (X : Fin n → T.A) (j) :
    T.vector b ((T.t : T.R) • X) j = T.σ (T.vector b X j) := by
  unfold vector
  obtain ⟨i,c⟩ := order b n j
  obtain ⟨⟨u,v⟩,h⟩ := T.coords.surjective (X i)
  cases c <;> simp [encode,T.smul_t,← h,T.shift_apply]

theorem vector_surj (b : Bool) : Function.Surjective (T.vector (n := n) b) := by
  intro Y
  refine ⟨T.encode.symm (Y ∘ (order b n).symm),funext fun j => ?_⟩
  simp [vector]

theorem rows_surj (b : Bool) {X : Fin n → T.A} (h : LinearIndependent T.Δᵐᵒᵖ X) :
    Function.Surjective (T.rows b X) := by
  intro y
  obtain ⟨Y,rfl⟩ := T.vector_surj b y
  obtain ⟨r,hr⟩ := T.interpolate_R h Y
  exact ⟨r,congrArg (T.vector b) (show r • X = Y from funext hr)⟩

end Twins
end
end FreeCenter
