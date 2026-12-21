module

public import FreeCenter.Graph.Binary
public import FreeCenter.Graph.Search

/-! A single finite-oracle algorithm from a primitive recursive family
of vertex words. See `thm:graph`(b). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace WP


open Encodable
open scoped Computability

structure Program where
  a : ℕ → W
  pr : Primrec a
  b : W

namespace Program

variable {G : Type*} [Group G] {x y : G} {S : Set ℕ} (p : Program)

/-- A positive answer is certified by positive expressions for both
generators. A negative answer is certified by a commuting word whose
commutator with one of the generators is nontrivial. -/
structure Valid (x y : G) (S : Set ℕ) : Prop where
  generators : PositivePair x y
  yes : ∀ n, n ∈ S → PositivePair (eval x y (p.a n)) (eval x y p.b)
  converse : ∀ n, Subgroup.closure ({eval x y (p.a n),eval x y p.b} : Set G) = ⊤ → n ∈ S
  no : ∀ n, n ∉ S → ∃ z, Commute z (eval x y (p.a n)) ∧ Commute z (eval x y p.b) ∧
    z ∉ Subgroup.center G

abbrev Trial := (Bool × Bool) × W × W

def trial (m : ℕ) := (decode (α := Trial) m).getD default

theorem trial_pr : Primrec trial := Primrec.option_getD.comp Primrec.decode (Primrec.const _)

def tag (m : ℕ) : ℕ := bif (trial m).1.1 then 0 else 1

def cquery (l r : W) := query (l ++ r) (r ++ l)

theorem cquery_pr : Primrec₂ cquery :=
  Primrec₂.mk <| query_pr.comp (Primrec.list_append.comp Primrec.fst Primrec.snd)
    (Primrec.list_append.comp Primrec.snd Primrec.fst)

theorem cquery_iff (x y : G) (l r : W) :
    cquery l r ∈ problem x y ↔ Commute (eval x y l) (eval x y r) := by
  rw [cquery,query_mem,eval_append,eval_append]
  rfl

def requests (i : ℕ) : ℕ × ℕ × ℕ :=
  let a := p.a i.unpair.1
  let c := trial i.unpair.2
  (bif c.1.1 then query (replace a p.b c.2.1) [false] else cquery c.2.1 a,
   bif c.1.1 then query (replace a p.b c.2.2) [true] else cquery c.2.1 p.b,
   cquery c.2.1 [c.1.2])

theorem requests_pr : Primrec p.requests := by
  have ha := p.pr.comp (Primrec.fst.comp Primrec.unpair)
  have hc := trial_pr.comp (Primrec.snd.comp Primrec.unpair)
  have hb := Primrec.const (α := ℕ) p.b
  have h := Primrec.fst.comp (Primrec.fst.comp hc)
  have hu := Primrec.fst.comp (Primrec.snd.comp hc)
  have hv := Primrec.snd.comp (Primrec.snd.comp hc)
  exact Primrec.pair (Primrec.cond h
    (query_pr.comp (replace_pr ha hb hu) (Primrec.const [false])) (cquery_pr.comp hu ha))
    (Primrec.pair (Primrec.cond h
      (query_pr.comp (replace_pr ha hb hv) (Primrec.const [true])) (cquery_pr.comp hu hb))
      (cquery_pr.comp hu (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst.comp hc))
        (Primrec.const []))))

def search : Search :=
  ⟨tag,Primrec.cond (Primrec.fst.comp (Primrec.fst.comp trial_pr)) (Primrec.const 0)
    (Primrec.const 1),p.requests,p.requests_pr⟩

theorem tag_yes {m} (h : (trial m).1.1 = true) : p.search.tag m = 0 := by
  simp [search,tag,h]

theorem tag_no {m} (h : (trial m).1.1 = false) : p.search.tag m = 1 := by
  simp [search,tag,h]

theorem positive (x y : G) (n m : ℕ) (h : (trial m).1.1 = true) :
    p.search.passes (problem x y) n m ↔
      eval (eval x y (p.a n)) (eval x y p.b) (trial m).2.1 = x ∧
      eval (eval x y (p.a n)) (eval x y p.b) (trial m).2.2 = y := by
  simp only [Search.passes,search,requests,tag,Nat.unpair_pair,h,Bool.cond_true,
    query_mem,eval_replace,eval_first,eval_second,true_or,and_true]

theorem negative (x y : G) (n m : ℕ) (h : (trial m).1.1 = false) :
    p.search.passes (problem x y) n m ↔
      let z := eval x y (trial m).2.1
      Commute z (eval x y (p.a n)) ∧ Commute z (eval x y p.b) ∧
      ¬Commute z (letter x y (trial m).1.2) := by
  simp only [Search.passes,search,requests,tag,Nat.unpair_pair,h,Bool.cond_false,
    cquery_iff,eval_cons,eval_nil,mul_one,one_ne_zero,false_or]

theorem is_central {z : G} (h : PositivePair x y) (hx : Commute z x) (hy : Commute z y) :
    z ∈ Subgroup.center G := by
  rw [← Generates.centralizer h.spans,Subgroup.mem_centralizer_iff]
  rintro a (rfl | ha)
  · exact hx.symm.eq
  obtain rfl := Set.mem_singleton_iff.mp ha
  exact hy.symm.eq

variable {p}

theorem Valid.yes_iff (h : p.Valid x y S) (n : ℕ) :
    n ∈ S ↔ ∃ u v : W, eval (eval x y (p.a n)) (eval x y p.b) u = x ∧
      eval (eval x y (p.a n)) (eval x y p.b) v = y := by
  constructor
  · intro hn
    obtain ⟨u,hu⟩ := onto (h.yes n hn) x
    obtain ⟨v,hv⟩ := onto (h.yes n hn) y
    exact ⟨u,v,hu,hv⟩
  · rintro ⟨u,v,hu,hv⟩
    apply h.converse
    apply top_unique
    rw [← h.generators.spans]
    apply (Subgroup.closure_le _).mpr
    have hx := in_closure (eval x y (p.a n)) (eval x y p.b) u
    have hy := in_closure (eval x y (p.a n)) (eval x y p.b) v
    rw [hu] at hx
    rw [hv] at hy
    exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)

theorem Valid.total (h : p.Valid x y S) (n : ℕ) :
    ∃ m, p.search.passes (problem x y) n m := by
  by_cases hn : n ∈ S
  · obtain ⟨u,v,hu,hv⟩ := (h.yes_iff n).mp hn
    let m := encode ((true,false),u,v)
    have hm : trial m = ((true,false),u,v) := by simp [m,trial]
    exact ⟨m,(p.positive _ _ _ _ (by rw [hm])).mpr (by rw [hm]; exact ⟨hu,hv⟩)⟩
  · obtain ⟨z,ha,hb,hz⟩ := h.no n hn
    obtain ⟨u,rfl⟩ := onto h.generators z
    have hex : ∃ t, ¬ Commute (eval x y u) (letter x y t) := by
      by_contra! hn
      exact hz (is_central h.generators (hn false) (hn true))
    obtain ⟨t,ht⟩ := hex
    let m := encode ((false,t),u,([] : W))
    have hm : trial m = ((false,t),u,[]) := by simp [m,trial]
    exact ⟨m,(p.negative _ _ _ _ (by rw [hm])).mpr (by rw [hm]; exact ⟨ha,hb,ht⟩)⟩

theorem Valid.sound (h : p.Valid x y S) (n m : ℕ)
    (hm : p.search.passes (problem x y) n m) : p.search.tag m = bit S n := by
  cases ht : (trial m).1.1 with
  | true =>
    rw [p.tag_yes ht,eq_comm,bit_zero]
    exact (h.yes_iff n).mpr ⟨_,_,(p.positive _ _ _ _ ht).mp hm⟩
  | false =>
    obtain ⟨ha,hb,hc⟩ := (p.negative _ _ _ _ ht).mp hm
    have hn : n ∉ S := fun hn => hc
      (Subgroup.mem_center_iff.mp (is_central (h.yes n hn) ha hb) _).symm
    rw [p.tag_no ht]
    simp [bit,hn]

theorem Valid.reduction (h : p.Valid x y S) :
    p.search.run (bit (problem x y)) = oracle S ∧ oracle S ≤ᵀ oracle (problem x y) :=
  p.search.correct h.total h.sound

end Program
end WP
end
end FreeCenter
