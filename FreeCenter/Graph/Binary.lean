module

public import FreeCenter.Graph.Quotient
public import Mathlib.Computability.Primrec.List

/-! Binary positive words and the signed word problem in `thm:graph`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace WP


abbrev W := List Bool

def letter {α : Type*} (x y : α) (b : Bool) := bif b then y else x

def eval {G : Type*} [Monoid G] (x y : G) (l : W) : G := (l.map (letter x y)).prod

def replace (u v l : W) := l.flatMap (letter u v)

def power (u : W) (n : ℕ) := (List.range n).flatMap (fun _ => u)

variable {α G H : Type*} [Monoid G] [Monoid H]

@[simp] theorem eval_nil (x y : G) : eval x y [] = 1 := rfl
@[simp] theorem eval_cons (x y : G) (b : Bool) (l : W) :
    eval x y (b :: l) = letter x y b * eval x y l := rfl

@[simp] theorem eval_first (x y : G) : eval x y [false] = x := mul_one _
@[simp] theorem eval_second (x y : G) : eval x y [true] = y := mul_one _

@[simp] theorem eval_append (x y : G) (l r : W) :
    eval x y (l ++ r) = eval x y l * eval x y r := by
  simp [eval]

theorem eval_map (f : G →* H) (x y : G) (l : W) :
    eval (f x) (f y) l = f (eval x y l) := by
  induction l with
  | nil => exact (map_one f).symm
  | cons b l ih => cases b <;> simp only [eval_cons,ih,map_mul] <;> rfl

theorem eval_replace (x y : G) (u v l : W) :
    eval x y (replace u v l) = eval (eval x y u) (eval x y v) l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change eval x y (letter u v b ++ replace u v l) = _
    rw [eval_append,ih,eval_cons]
    cases b <;> rfl

theorem eval_power (x y : G) (u : W) (n : ℕ) :
    eval x y (power u n) = eval x y u ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    simp only [power,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,eval_append,pow_succ]
    rw [← ih]
    rfl

section
variable [Primcodable α]

theorem letter_pr {β : Type*} [Primcodable β] {x y : α → β} {b : α → Bool}
    (hx : Primrec x) (hy : Primrec y) (hb : Primrec b) :
    Primrec fun a => letter (x a) (y a) (b a) := hb.cond hy hx

theorem replace_pr {u v l : α → W} (hu : Primrec u) (hv : Primrec v) (hl : Primrec l) :
    Primrec fun a => replace (u a) (v a) (l a) :=
  Primrec.list_flatMap (g := fun a => letter (u a) (v a)) hl <|
    Primrec₂.mk <| letter_pr (hu.comp Primrec.fst) (hv.comp Primrec.fst) Primrec.snd

theorem power_pr (u : W) : Primrec (power u) :=
  Primrec.list_flatMap (g := fun _ _ => u) Primrec.list_range <| Primrec₂.mk (Primrec.const u)

end

section

variable {K : Type*} [Group K] {x y : K}

theorem representatives (h : PositivePair x y) (a : K) :
    ∃ b l, eval x y (b :: l) = a := by
  have ha : a ∈ Subsemigroup.closure ({x,y} : Set K) := (Eq.symm h) ▸ Subsemigroup.mem_top _
  induction ha using Subsemigroup.closure_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · exact ⟨false,[],eval_first ..⟩
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact ⟨true,[],eval_second ..⟩
  | mul a b _ _ ha hb =>
    obtain ⟨p,l,rfl⟩ := ha
    obtain ⟨q,r,rfl⟩ := hb
    exact ⟨p,l ++ q :: r,eval_append _ _ (p :: l) (q :: r)⟩

theorem onto (h : PositivePair x y) : Function.Surjective (eval x y) := by
  intro a
  obtain ⟨b,l,e⟩ := representatives h a
  exact ⟨_,e⟩

theorem in_closure (x y : K) (l : W) : eval x y l ∈ Subgroup.closure ({x,y} : Set K) := by
  induction l with
  | nil => exact Subgroup.one_mem _
  | cons b l ih =>
    apply Subgroup.mul_mem _ _ ih
    apply Subgroup.subset_closure
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Conventional oracle for the word problem, on signed words.
False selects the first generator and the second bit indicates inversion. -/
abbrev Signed := List (Bool × Bool)

def signed (x y : K) (l : Signed) : K :=
  (l.map fun p => bif p.2 then (letter x y p.1)⁻¹ else letter x y p.1).prod

open Encodable

def problem (x y : K) : Set ℕ := {n | signed x y ((decode (α := Signed) n).getD []) = 1}

def query (u v : W) : ℕ :=
  encode ((u.map fun b => (b,false)) ++ (v.reverse.map fun b => (b,true)))

theorem query_pr : Primrec₂ query := by
  apply Primrec₂.mk
  exact Primrec.encode.comp <| Primrec.list_append.comp
    (Primrec.list_map (g := fun _ b => (b,false)) Primrec.fst
      (Primrec₂.mk (Primrec.snd.pair (Primrec.const _))))
    (Primrec.list_map (g := fun _ b => (b,true)) (Primrec.list_reverse.comp Primrec.snd)
      (Primrec₂.mk (Primrec.snd.pair (Primrec.const _))))

@[simp] theorem query_mem (x y : K) (u v : W) :
    query u v ∈ problem x y ↔ eval x y u = eval x y v := by
  simp [query,problem,signed,eval,List.map_reverse,Function.comp_def]
  conv_rhs => rw [← mul_inv_eq_one, List.prod_inv_reverse, List.map_map]
  rfl

end

end WP
end
end FreeCenter
