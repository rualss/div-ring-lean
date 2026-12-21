module

public import FreeCenter.Module.Injective
public import FreeCenter.Module.RightDifference

/-! The opposite quadratic factors and the t⁻¹ convention in
`prop:module`(d), with an explicit isomorphism of their product with
the opposite of R. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

open MulOpposite

variable {k : Type v} [Field k] {A E : Type u} [DivisionRing E] [DivisionRing A]
  [Algebra k E] [Algebra k A]

def Grading.opposite (G : Grading A) : Grading Aᵐᵒᵖ where
  proj := (opAddEquiv.toAddMonoidHom.comp G.proj).comp opAddEquiv.symm.toAddMonoidHom
  one := congrArg op G.one
  idem x := congrArg op (G.idem _)
  mul x y := by
    change op (G.proj (y.unop*x.unop)) = (x-op (G.proj x.unop))*op (G.proj y.unop) +
      op (G.proj x.unop)*(y-op (G.proj y.unop))
    rw [G.mul,op_add,op_mul,op_mul,op_sub,op_sub,op_unop,op_unop,add_comm]

/-- Passing to opposite rings uses the inverses of the two letters. -/
def flipUnit {R : Type*} [Ring R] (u : Rˣ) : Rᵐᵒᵖˣ := Units.opEquiv.symm (op u⁻¹)

theorem flipUnit_val {R : Type*} [Ring R] (u : Rˣ) : (flipUnit u : Rᵐᵒᵖ) = op (↑u⁻¹ : R) := rfl
theorem flipUnit_mul {R : Type*} [Ring R] (u v : Rˣ) : flipUnit (u*v) = flipUnit u * flipUnit v := by
  apply Units.ext
  rw [Units.val_mul,flipUnit_val,flipUnit_val,flipUnit_val,mul_inv_rev,Units.val_mul,op_mul]

theorem flipUnit_conj (u : Aˣ) (x : A) :
    ad (flipUnit u) (op x) = op (ad u x) := by
  rw [ad_apply,ad_apply,op_mul,op_mul]
  change op (↑u⁻¹ : A)*op x*op (u : A) = _
  rw [mul_assoc]

theorem flipUnit_odd {G : Grading A} {u : Aˣ} (h : G.Odd u) :
    G.opposite.Odd (flipUnit u) := by
  have hh : G.Odd (↑u⁻¹ : A) := by rw [Units.val_inv_eq_inv_val]; exact h.inv
  exact congrArg op hh

theorem flipUnit_square {u : Aˣ} {c : Eˣ} {f : E →ₐ[k] A} (h : umap f c = u^2) :
    umap (AlgHom.op f) (flipUnit c) = (flipUnit u)^2 := by
  rw [pow_two,← flipUnit_mul,← pow_two,← h]
  rfl

theorem opposite_range {G : Grading A} {f : E →ₐ[k] A}
    (h : f.toRingHom.fieldRange = G.even) :
    (AlgHom.op f).toRingHom.fieldRange = G.opposite.even := by
  ext x
  have he : x ∈ G.opposite.even ↔ x.unop ∈ G.even :=
    ⟨fun h => congrArg unop h,fun h => congrArg op h⟩
  rw [he,← h,RingHom.mem_fieldRange,RingHom.mem_fieldRange]
  exact ⟨fun ⟨a,ha⟩ => ⟨a.unop,congrArg unop ha⟩,fun ⟨a,ha⟩ => ⟨op a,congrArg op ha⟩⟩

theorem repr_of_graded {G : Grading A} {f : E →ₐ[k] A} {s : Aˣ}
    (he : f.toRingHom.fieldRange = G.even) (hs : G.Odd s) (x : A) :
    ∃! p : E × E, f p.1 + f p.2*s = x := by
  let P : Piece.{u} k := ⟨E,A,f,G,he,s,hs⟩
  exact P.decomposition x

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)

def opposite : Twins.{u} k where
  E := T.Eᵐᵒᵖ
  A := T.Aᵐᵒᵖ
  B := T.Bᵐᵒᵖ
  f := AlgHom.op T.f
  g := AlgHom.op T.g
  s₀ := flipUnit T.s₀
  s₁ := flipUnit T.s₁
  c := flipUnit T.c
  σ := AlgEquiv.op T.σ
  τ := AlgEquiv.op T.τ
  GA := T.GA.opposite
  GB := T.GB.opposite
  even₀ := opposite_range T.even₀
  even₁ := opposite_range T.even₁
  odd₀ := flipUnit_odd T.odd₀
  odd₁ := flipUnit_odd T.odd₁
  fixed := congrArg op (show T.σ (↑T.c⁻¹ : T.E) = ↑T.c⁻¹ by
    rw [Units.val_inv_eq_inv_val,map_inv₀,T.fixed])
  flip x := congrArg op (T.flip x.unop)
  square₀ := flipUnit_square T.square₀
  square₁ := flipUnit_square T.square₁
  conj₀ a := (flipUnit_conj _ _).trans (congrArg op (T.conj₀ a.unop))
  conj₁ a := (flipUnit_conj _ _).trans (congrArg op (T.conj₁ a.unop))
  repr₀ := repr_of_graded (opposite_range T.even₀) (flipUnit_odd T.odd₀)
  repr₁ := repr_of_graded (opposite_range T.even₁) (flipUnit_odd T.odd₁)

theorem opposite_closed (h : DifferenceClosed T.σ) : DifferenceClosed T.opposite.σ := h.opposite

def reverse : T.opposite.R ≃+* T.Rᵐᵒᵖ :=
  (RingEquiv.opOp T.opposite.R).trans
    (RingEquiv.op (Amalgam.opposite T.f.toRingHom T.g.toRingHom)).symm

theorem reverse_A (a : T.A) : T.reverse (T.opposite.i₀ (op a)) = op (T.i₀ a) :=
  Amalgam.fromOpp_left T.f.toRingHom T.g.toRingHom (op a)

theorem reverse_B (a : T.B) : T.reverse (T.opposite.i₁ (op a)) = op (T.i₁ a) :=
  Amalgam.fromOpp_right T.f.toRingHom T.g.toRingHom (op a)

theorem reverse_s : T.reverse (T.opposite.s) = op (↑T.s⁻¹ : T.R) := by
  conv_rhs => rw [s,← map_inv,j₀_val]
  exact T.reverse_A _

theorem reverse_s' : T.reverse (T.opposite.s') = op (↑T.s'⁻¹ : T.R) := by
  conv_rhs => rw [s',← map_inv,j₁_val]
  exact T.reverse_B _

theorem reverse_t : T.reverse T.opposite.t = op (↑T.t⁻¹ : T.R) := by
  apply (Units.mul_left_inj (Units.map T.reverse.toRingHom.toMonoidHom T.opposite.s)).mp
  change _ * T.reverse T.opposite.s = _ * T.reverse T.opposite.s
  rw [← map_mul,← Units.val_mul,T.opposite.ts,T.reverse_s',T.reverse_s,← op_mul,← Units.val_mul,
    ← mul_inv_rev,T.ts]

theorem reverse_delta : T.reverse T.opposite.δ = op ((↑T.t⁻¹ : T.R) - 1) := by
  rw [δ,map_sub,map_one,T.reverse_t,op_sub,op_one]

end Twins
end
end FreeCenter
