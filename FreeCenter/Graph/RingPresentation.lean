module

public import FreeCenter.Graph.RingLaws

/-! Completeness for the ordinary ring presentation follows by
interpreting the terms in the quotient by derivability. No
enumerability of the resulting word problem is assumed.
See `thm:graph`(c). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace WP


namespace RingTerms

open Proofs

variable {T : Type v} [Zero T] [One T] [Add T] [Neg T] [Mul T]


variable (R : Eqn T → Prop)

def eqSetoid : Setoid T where
  r := Derives op (laws R)
  iseqv := ⟨Derives.refl,Derives.symm,Derives.trans⟩

abbrev Q := Quotient (eqSetoid R)

def rep := Quotient.mk (eqSetoid R)

local instance : Zero (Q R) := ⟨rep R 0⟩
local instance : One (Q R) := ⟨rep R 1⟩
local instance : Mul (Q R) := ⟨Quotient.map₂ (· * ·) (fun _ _ h _ _ k => Derives.congr 0 h k)⟩
local instance : Add (Q R) := ⟨Quotient.map₂ (· + ·) (fun _ _ h _ _ k => Derives.congr 1 h k)⟩
local instance : Neg (Q R) :=
  ⟨Quotient.map (fun x => -x) (fun _ _ h => Derives.congr 2 h (Derives.refl 0))⟩

theorem ax_eq {a b : T} (h : laws R (a,b)) : rep R a = rep R b :=
  Quotient.sound (Derives.ax h)

local instance : Ring (Q R) := by
  apply Ring.ofMinimalAxioms
  · intro x y z
    refine Quotient.inductionOn₃ x y z (fun x y z => ?_)
    exact ax_eq R (Or.inr (Or.inl ⟨(x,y,z),rfl⟩))
  · intro x
    refine Quotient.inductionOn x (fun x => ?_)
    exact ax_eq R (Or.inr (Or.inr (Or.inl ⟨x,rfl⟩)))
  · intro x
    refine Quotient.inductionOn x (fun x => ?_)
    exact ax_eq R (Or.inr (Or.inr (Or.inr (Or.inl ⟨x,rfl⟩))))
  · intro x y z
    refine Quotient.inductionOn₃ x y z (fun x y z => ?_)
    exact ax_eq R (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(x,y,z),rfl⟩)))))
  · intro x
    refine Quotient.inductionOn x (fun x => ?_)
    exact ax_eq R (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x,rfl⟩))))))
  · intro x
    refine Quotient.inductionOn x (fun x => ?_)
    exact ax_eq R (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x,rfl⟩)))))))
  · intro x y z
    refine Quotient.inductionOn₃ x y z (fun x y z => ?_)
    exact ax_eq R (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(x,y,z),rfl⟩))))))))
  · intro x y z
    refine Quotient.inductionOn₃ x y z (fun x y z => ?_)
    exact ax_eq R (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨(x,y,z),rfl⟩)))))))))

theorem interprets : Interprets R (rep R) :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ h => ax_eq R (Or.inl h)⟩

/-- An algebra presentation via the universal property of the
relations. Term constructors are primitive recursive. Any assignment
of the generators respecting the defining equations must respect all
equalities in the presented ring. Only rings of the size of the term
universe are needed as test rings. -/
def RingRE (A : Type u) [Ring A] :=
  ∃ (T : Type v) (_ : Primcodable T) (_ : Zero T) (_ : One T) (_ : Add T) (_ : Neg T)
    (_ : Mul T) (R : Eqn T → Prop) (f : T → A),
    Primrec₂ ((· * ·) : T → T → T) ∧ Primrec₂ ((· + ·) : T → T → T) ∧
    Primrec (fun x : T => -x) ∧ REPred R ∧ Function.Surjective f ∧ Interprets R f ∧
    ∀ (B : Type v) [Ring B] (g : T → B), Interprets R g → ∀ x y, f x = f y → g x = g y

theorem to_presentation {A : Type u} [Ring A] (h : RingRE.{u,v} A) :
    REPresentation.{u,v} A := by
  obtain ⟨T,co,z,o,ad,ng,m,R,f,hm,ha,hn,hr,hf,hi,hfull⟩ := h
  refine ⟨⟨T,op,effective hm ha hn,f,hf,hi.mul,laws R,?_⟩,laws_re R hr hm ha hn⟩
  exact fun a b => ⟨fun h => Quotient.exact (hfull (Q R) (rep R) (interprets R) a b h),
    hi.sound⟩

end RingTerms
end WP
end
end FreeCenter
