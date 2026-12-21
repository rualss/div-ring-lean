module

public import Mathlib.Computability.RE
public import Mathlib.Data.Set.Finite.Basic

/-! Primitive recursive certificates for r.e. relations, and closure
under existential quantification, for `thm:graph`(c). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace WP


open Nat.Partrec.Code Encodable

variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem certificates {p : α → Prop} (hp : REPred p) :
    ∃ r : α → ℕ → Bool, Primrec₂ r ∧ ∀ x, p x ↔ ∃ k, r x k = true := by
  obtain ⟨c,hc⟩ := exists_code.mp hp
  let r (x : α) (k : ℕ) := decide (evaln k c (encode x) = some (encode ()))
  have hr : Primrec₂ r := Primrec₂.mk <| (Primrec.eq.comp
    (primrec_evaln.comp ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))
    (Primrec.const (some (encode ())))).decide
  refine ⟨r,hr,fun x => ?_⟩
  have he := evaln_complete (c := c) (n := encode x) (x := encode ())
  rw [hc] at he
  have hx : ∃ t : Unit, encode t = 0 := ⟨(),rfl⟩
  simpa [r,Option.mem_def,hx] using he

theorem certify {r : α → ℕ → Bool} (hr : Primrec₂ r) :
    REPred fun x => ∃ k, r x k = true := by
  have h : Partrec (fun x => Nat.rfind fun k => Part.some (r x k)) :=
    Partrec.rfind hr.to_comp.partrec
  apply h.dom_re.of_eq
  intro x
  refine Nat.rfind_dom.trans ?_
  simp

theorem re_comp {p : α → Prop} {f : β → α} (hp : REPred p) (hf : Primrec f) :
    REPred (fun b => p (f b)) :=
  Partrec.comp hp hf.to_comp

theorem re_and {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred (fun a => p a ∧ q a) := by
  obtain ⟨r,hr,hr'⟩ := certificates hp
  obtain ⟨s,hs,hs'⟩ := certificates hq
  let c (a : α) (n : ℕ) := r a n.unpair.1 && s a n.unpair.2
  have hc : Primrec₂ c := Primrec₂.mk <| Primrec.and.comp
    (hr.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    (hs.comp Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  apply (certify hc).of_eq
  intro a
  simp only [c,hr',hs',Bool.and_eq_true]
  constructor
  · rintro ⟨n,h,k⟩
    exact ⟨⟨_,h⟩,⟨_,k⟩⟩
  · rintro ⟨⟨m,h⟩,⟨n,k⟩⟩
    exact ⟨Nat.pair m n,by simp [h,k]⟩

def read [Inhabited β] (n : ℕ) : β := (decode n).getD default

theorem read_pr [Inhabited β] : Primrec (read (β := β)) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

@[simp] theorem read_code [Inhabited β] (b : β) : read (encode b) = b := by simp [read]

theorem re_exists [Inhabited β] {p : α → β → Prop}
    (hp : REPred (fun u : α × β => p u.1 u.2)) : REPred (fun a => ∃ b, p a b) := by
  obtain ⟨r,hr,hr'⟩ := certificates hp
  let c (a : α) (n : ℕ) := r (a,read n.unpair.1) n.unpair.2
  have hc : Primrec₂ c := Primrec₂.mk <| hr.comp
    (Primrec.fst.pair (read_pr.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  apply (certify hc).of_eq
  intro a
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,(hr' (a,read n.unpair.1)).mpr ⟨_,h⟩⟩
  · rintro ⟨b,h⟩
    obtain ⟨k,hk⟩ := (hr' (a,b)).mp h
    exact ⟨Nat.pair (encode b) k,by simp [c,hk]⟩

theorem re_finite (s : Set α) (h : s.Finite) : REPred (· ∈ s) := by
  classical
  have hs : PrimrecPred (· ∈ s) := by
    induction s,h using Set.Finite.induction_on with
    | empty => exact (Primrec.eq.comp (Primrec.const (α := α) 0) (Primrec.const 1)).of_eq (fun _ => by simp)
    | @insert x s _ _ ih => exact (Primrec.eq.comp Primrec.id (Primrec.const x)).or ih
  exact hs.computablePred.to_re


theorem re_or {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred (fun a => p a ∨ q a) := by
  obtain ⟨r,hr,hr'⟩ := certificates hp
  obtain ⟨s,hs,hs'⟩ := certificates hq
  let c (a : α) (n : ℕ) := r a n || s a n
  have hc : Primrec₂ c := Primrec₂.mk <| Primrec.or.comp hr hs
  apply (certify hc).of_eq
  intro a
  simp only [c,hr',hs',Bool.or_eq_true,exists_or]

theorem re_range {f : α → β} (hf : Primrec f) : REPred (fun y => y ∈ Set.range f) := by
  cases isEmpty_or_nonempty α with
  | inl h => exact re_finite _ (Set.finite_empty.subset (by rintro _ ⟨x,_⟩; exact isEmptyElim x))
  | inr h =>
    let _ := Classical.inhabited_of_nonempty h
    exact re_exists (p := fun b a => f a = b)
      (Primrec.eq.comp (hf.comp Primrec.snd) Primrec.fst).computablePred.to_re

end WP
end
end FreeCenter
