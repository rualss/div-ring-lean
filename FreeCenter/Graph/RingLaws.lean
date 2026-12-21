module

public import FreeCenter.Graph.Presentation
public import Mathlib.Algebra.Ring.MinimalAxioms

/-! R.e. presentations of noncommutative rings, using ordinary
defining relations. The eight schemes below suffice for the ring
axioms, including additive commutativity. See `thm:graph`(c). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace WP


namespace RingTerms

open Proofs

variable {T : Type v} [Zero T] [One T] [Add T] [Neg T] [Mul T]

def op : Ops T := fun n x y => if n = 0 then x*y else if n = 1 then x+y else -x

variable (R : Eqn T → Prop)

def laws (e : Eqn T) : Prop :=
  R e ∨
  e ∈ Set.range (fun u : T × T × T => ((u.1+u.2.1)+u.2.2,u.1+(u.2.1+u.2.2))) ∨
  e ∈ Set.range (fun x : T => (0+x,x)) ∨
  e ∈ Set.range (fun x : T => (-x+x,0)) ∨
  e ∈ Set.range (fun u : T × T × T => ((u.1*u.2.1)*u.2.2,u.1*(u.2.1*u.2.2))) ∨
  e ∈ Set.range (fun x : T => (1*x,x)) ∨
  e ∈ Set.range (fun x : T => (x*1,x)) ∨
  e ∈ Set.range (fun u : T × T × T => (u.1*(u.2.1+u.2.2),u.1*u.2.1+u.1*u.2.2)) ∨
  e ∈ Set.range (fun u : T × T × T => ((u.1+u.2.1)*u.2.2,u.1*u.2.2+u.2.1*u.2.2))

section
variable [Primcodable T]

omit [Zero T] [One T] in
theorem effective (hm : Primrec₂ ((· * ·) : T → T → T))
    (ha : Primrec₂ ((· + ·) : T → T → T)) (hn : Primrec (fun x : T => -x)) :
    Effective (op (T := T)) := by
  have x := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := T × T))
  have y := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := T × T))
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (hm.comp x y)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1)) (ha.comp x y) (hn.comp x))

theorem laws_re (hr : REPred R) (hm : Primrec₂ ((· * ·) : T → T → T))
    (ha : Primrec₂ ((· + ·) : T → T → T)) (hn : Primrec (fun x : T => -x)) :
    REPred (laws R) := by
  have x := Primrec.fst (α := T) (β := T × T)
  have y := Primrec.fst.comp (Primrec.snd (α := T) (β := T × T))
  have z := Primrec.snd.comp (Primrec.snd (α := T) (β := T × T))
  unfold laws
  refine re_or hr (re_or (re_range ?_) (re_or (re_range ?_) (re_or (re_range ?_)
    (re_or (re_range ?_) (re_or (re_range ?_) (re_or (re_range ?_)
      (re_or (re_range ?_) (re_range ?_))))))))
  · exact (ha.comp (ha.comp x y) z).pair (ha.comp x (ha.comp y z))
  · exact (ha.comp (Primrec.const 0) Primrec.id).pair Primrec.id
  · exact (ha.comp hn Primrec.id).pair (Primrec.const 0)
  · exact (hm.comp (hm.comp x y) z).pair (hm.comp x (hm.comp y z))
  · exact (hm.comp (Primrec.const 1) Primrec.id).pair Primrec.id
  · exact (hm.comp Primrec.id (Primrec.const 1)).pair Primrec.id
  · exact (hm.comp x (ha.comp y z)).pair (ha.comp (hm.comp x y) (hm.comp x z))
  · exact (hm.comp (ha.comp x y) z).pair (ha.comp (hm.comp x z) (hm.comp y z))

end

/-- An assignment of values to all terms extending a choice of
generators and satisfying the given defining equations. -/
structure Interprets {A : Type*} [Ring A] (f : T → A) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  add : ∀ a b, f (a+b) = f a + f b
  mul : ∀ a b, f (a*b) = f a * f b
  neg : ∀ a, f (-a) = -f a
  eq : ∀ a b, R (a,b) → f a = f b

variable {R} {A : Type*} [Ring A] {f : T → A}

theorem Interprets.sound (h : Interprets R f) {a b : T}
    (hd : Derives op (laws R) a b) : f a = f b := by
  induction hd with
  | @ax a b h' =>
    rcases h' with hr | ⟨⟨x,y,z⟩,he⟩ | ⟨x,he⟩ | ⟨x,he⟩ | ⟨⟨x,y,z⟩,he⟩ |
      ⟨x,he⟩ | ⟨x,he⟩ | ⟨⟨x,y,z⟩,he⟩ | ⟨⟨x,y,z⟩,he⟩
    · exact h.eq a b hr
    all_goals
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [h.add,h.zero,h.mul,h.neg,h.one,add_assoc,mul_assoc,mul_add,add_mul]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | congr n _ _ ih ih' =>
    unfold op
    split_ifs <;> simp only [h.mul,h.add,h.neg,ih,ih']

end RingTerms
end WP
end
end FreeCenter
