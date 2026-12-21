module

public import Mathlib.Computability.TuringDegree

/-! A uniform oracle search with three tests at each stage.
The positive branch uses only two positive tests. See `thm:graph`(b,c). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace WP


open scoped Computability

open Classical in
def bit (A : Set ℕ) (n : ℕ) : ℕ := if n ∈ A then 0 else 1

@[simp] theorem bit_zero (A : Set ℕ) (n : ℕ) : bit A n = 0 ↔ n ∈ A := by
  simp [bit]

def oracle (A : Set ℕ) (n : ℕ) := Part.some (bit A n)

def rel (o f : ℕ → ℕ) : Prop := Nat.RecursiveIn {fun i => Part.some (o i)} (fun i => Part.some (f i))

variable {o f g : ℕ → ℕ}

theorem rel.base (hf : Primrec f) : rel o f := Primrec.nat_iff.mp hf |>.recursiveIn

theorem rel.ask (o : ℕ → ℕ) : rel o o := .oracle _ rfl

theorem rel.comp (hf : rel o f) (hg : rel o g) : rel o (fun n => f (g n)) :=
  (Nat.RecursiveIn.comp hf hg).of_eq (fun _ => by simp)

theorem rel.pair (hf : rel o f) (hg : rel o g) : rel o (fun n => Nat.pair (f n) (g n)) :=
  (Nat.RecursiveIn.pair hf hg).of_eq (fun _ => by simp [Seq.seq])

/-- A zero tag votes yes. A nonzero tag votes no. -/
structure Search where
  tag : ℕ → ℕ
  tag_pr : Primrec tag
  test : ℕ → ℕ × ℕ × ℕ
  test_pr : Primrec test

namespace Search

variable (s : Search)

def passes (A : Set ℕ) (n m : ℕ) : Prop :=
  let q := s.test (Nat.pair n m)
  q.1 ∈ A ∧ q.2.1 ∈ A ∧ (s.tag m = 0 ∨ q.2.2 ∉ A)

def accepts (t i j k : ℕ) : ℕ :=
  if i = 0 ∧ j = 0 ∧ (t = 0 ∨ k ≠ 0) then 0 else 1

def check (o : ℕ → ℕ) (p : ℕ) : ℕ :=
  let q := s.test p
  accepts (s.tag p.unpair.2) (o q.1) (o q.2.1) (o q.2.2)

theorem check_iff (A : Set ℕ) (n m : ℕ) :
    s.check (bit A) (Nat.pair n m) = 0 ↔ s.passes A n m := by
  simp [check,accepts,passes]
  tauto

theorem check_rel (o : ℕ → ℕ) : rel o (s.check o) := by
  have p := rel.base (o := o) (s.tag_pr.comp (Primrec.snd.comp Primrec.unpair))
  have a := (rel.ask o).comp (.base (Primrec.fst.comp s.test_pr))
  have b := (rel.ask o).comp (.base (Primrec.fst.comp (Primrec.snd.comp s.test_pr)))
  have c := (rel.ask o).comp (.base (Primrec.snd.comp (Primrec.snd.comp s.test_pr)))
  let d (n : ℕ) := accepts n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2.unpair.1
    n.unpair.2.unpair.2.unpair.2
  have h : Primrec d := by
    have l := Primrec.fst.comp Primrec.unpair
    have r := Primrec.snd.comp Primrec.unpair
    have h₀ := Primrec.const (α := ℕ) 0
    exact Primrec.ite ((Primrec.eq.comp (l.comp r) h₀).and
      ((Primrec.eq.comp (l.comp (r.comp r)) h₀).and
        ((Primrec.eq.comp l h₀).or (Primrec.eq.comp (r.comp (r.comp r)) h₀).not)))
      h₀ (Primrec.const 1)
  have he := (rel.base h).comp (p.pair (a.pair (b.pair c)))
  unfold d at he
  simp only [Nat.unpair_pair] at he
  exact he

def run (o : ℕ → ℕ) (n : ℕ) : Part ℕ :=
  (Nat.rfind fun m => Part.some (decide (s.check o (Nat.pair n m) = 0))) >>=
    fun m => Part.some (s.tag m)

theorem recursive (o : ℕ → ℕ) : s.run o ≤ᵀ (fun n => Part.some (o n)) :=
  RecursiveIn.iff_nat.mpr <| Nat.RecursiveIn.comp (rel.base s.tag_pr)
    (Nat.RecursiveIn.rfind (s.check_rel o))

theorem correct {A B : Set ℕ}
    (ht : ∀ n, ∃ m, s.passes B n m)
    (hs : ∀ n m, s.passes B n m → s.tag m = bit A n) :
    s.run (bit B) = oracle A ∧ oracle A ≤ᵀ oracle B := by
  suffices he : s.run (bit B) = oracle A from
    ⟨he,he ▸ s.recursive (bit B)⟩
  ext1 n
  let p := fun m => Part.some (decide (s.check (bit B) (Nat.pair n m) = 0))
  have h (m) : true ∈ p m ↔ s.passes B n m := by simp [p,check_iff]
  obtain ⟨m,hm⟩ := ht n
  have hd := Nat.rfind_dom.mpr ⟨m,(h m).mpr hm,fun _ => trivial⟩
  have hmem := Part.get_mem hd
  specialize hs n _ ((h _).mp (Nat.rfind_spec hmem))
  unfold run
  rw [Part.eq_some_iff.mpr hmem]
  simp only [Bind.bind,Part.bind_some,hs,oracle]

end Search

end WP
end
end FreeCenter
