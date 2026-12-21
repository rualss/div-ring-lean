module

public import FreeCenter.Graph.Presentation
public import Mathlib.GroupTheory.FinitelyPresentedGroup

/-! Ordinary presentations by group relators. Relators are r.e.
as signed lists. We prove that the preceding proof enumeration
recovers precisely the kernel in the free group. See `thm:graph`(c). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace WP


namespace Relators

open Proofs FreeGroup

abbrev L (ι : Type*) := List (ι × Bool)

variable {ι : Type*} (R : Set (L ι))

def op : Ops (L ι) := fun n x y => if n = 0 then x ++ y else invRev x

def cancel (u : ι × Bool) : L ι := [u,(u.1,!u.2)]

def axioms (e : Eqn (L ι)) : Prop := e.2 = [] ∧ (e.1 ∈ R ∨ e.1 ∈ Set.range cancel)

variable [Primcodable ι]

theorem effective : Effective (op (ι := ι)) := by
  have ha := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := L ι × L ι))
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (Primrec.list_append.comp ha (Primrec.snd.comp Primrec.snd))
    (Primrec.list_reverse.comp (Primrec.list_map (g := fun _ p => (p.1,!p.2)) ha
      (Primrec₂.mk <| (Primrec.fst.comp Primrec.snd).pair
        (Primrec.not.comp (Primrec.snd.comp Primrec.snd)))))

theorem cancel_pr : Primrec (cancel (ι := ι)) :=
  Primrec.list_cons.comp Primrec.id
    (Primrec.list_cons.comp (Primrec.fst.pair (Primrec.not.comp Primrec.snd)) (Primrec.const []))

theorem axioms_re (hR : REPred (· ∈ R)) : REPred (axioms R) := by
  have he := (Primrec.eq.comp (Primrec.snd (α := L ι) (β := L ι))
    (Primrec.const [])).computablePred.to_re
  exact re_and he (re_comp (re_or hR (re_range cancel_pr)) Primrec.fst)

section
omit [Primcodable ι]

abbrev D := Derives op (axioms R)

theorem append {a b u v} (h : D R a b) (h' : D R u v) : D R (a ++ u) (b ++ v) :=
  .congr 0 h h'

theorem red {a b} (h : Red a b) : D R a b := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih =>
    apply ih.trans
    cases h with
    | @not l r x b =>
      have hc : D R (cancel (x,b)) [] := .ax ⟨rfl,Or.inr ⟨_,rfl⟩⟩
      exact append R (.refl l) (append R hc (.refl r))

theorem free {a b : L ι} (h : mk a = mk b) : D R a b := by
  obtain ⟨_,ha,hb⟩ := Red.exact.mp h
  exact (red R ha).trans (red R hb).symm

theorem onto : Function.Surjective (mk (α := ι)) :=
  fun x => Quot.exists_rep x

def killed : Subgroup (FreeGroup ι) where
  carrier := {g | ∃ l, mk l = g ∧ D R l []}
  one_mem' := ⟨[],rfl,.refl _⟩
  mul_mem' := by
    rintro a b ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
    exact ⟨u ++ v,rfl,append R hu hv⟩
  inv_mem' := by
    rintro a ⟨u,rfl,hu⟩
    exact ⟨invRev u,rfl,.congr 1 hu (.refl [])⟩

instance : (killed R).Normal where
  conj_mem := by
    rintro _ ⟨u,rfl,hu⟩ g
    obtain ⟨v,rfl⟩ := onto g
    refine ⟨v ++ u ++ invRev v,rfl,
      (append R (append R (.refl v) hu) (.refl (invRev v))).trans (free R ?_)⟩
    rw [List.append_nil,← mul_mk,← inv_mk,mul_inv_cancel,one_eq_mk]

theorem complete {a b : L ι} (h : mk a * (mk b)⁻¹ ∈ Subgroup.normalClosure (mk '' R)) :
    D R a b := by
  have hs : Subgroup.normalClosure (mk '' R) ≤ killed R := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨l,hl,rfl⟩
    exact ⟨l,rfl,.ax ⟨rfl,Or.inl hl⟩⟩
  obtain ⟨u,hu,hd⟩ := hs h
  have he : mk a = mk (u ++ b) := by rw [← mul_mk,hu,inv_mul_cancel_right]
  exact (free R he).trans (append R hd (.refl b))

variable {G : Type*} [Group G] (f : FreeGroup ι →* G)
    (ker : f.ker = Subgroup.normalClosure (mk '' R))

include ker in
theorem sound {a b : L ι} (h : D R a b) : f (mk a) = f (mk b) := by
  induction h with
  | @ax a b h =>
    obtain ⟨hb,ha⟩ := h
    change b = [] at hb
    subst b
    rw [← one_eq_mk,_root_.map_one]
    rcases ha with ha | ⟨⟨x,b⟩,he⟩
    · exact MonoidHom.mem_ker.mp (ker.symm ▸ Subgroup.subset_normalClosure ⟨a,ha,rfl⟩)
    · change cancel (x,b) = a at he
      subst a
      rw [← _root_.map_one f,one_eq_mk]
      exact congrArg f (Quot.sound Red.Step.cons_not)
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | congr n _ _ ih ih' =>
    by_cases hn : n = 0
    · simp only [op,hn,ite_true,← mul_mk,_root_.map_mul,ih,ih']
    simp only [op,hn,ite_false,← inv_mk,_root_.map_inv,ih]

end


/-- Presentation by generators with a primitive recursive coding,
and a recursively enumerable set of ordinary group relators. -/
def GroupRE (G : Type u) [Group G] :=
  ∃ (ι : Type v) (_ : Primcodable ι) (f : FreeGroup ι →* G) (R : Set (L ι)),
    Function.Surjective f ∧ REPred (· ∈ R) ∧ f.ker = Subgroup.normalClosure (mk '' R)

variable {G : Type u} [Group G]

theorem to_presentation (h : GroupRE.{u,v} G) : REPresentation.{u,v} G := by
  obtain ⟨ι,c,f,R,hf,hR,hker⟩ := h
  let _ := c
  refine ⟨⟨L ι,op,effective,fun l => f (mk l),hf.comp onto,?_,axioms R,?_⟩,axioms_re R hR⟩
  · intro a b
    exact _root_.map_mul f (mk a) (mk b)
  · intro a b
    refine ⟨fun h => complete R ?_,sound R f hker⟩
    rw [← hker,MonoidHom.mem_ker,_root_.map_mul,_root_.map_inv,h,mul_inv_cancel]

theorem finite [Group.IsFinitelyPresented G] : GroupRE.{u,0} G := by
  obtain ⟨n,f,hf,S,hS,hker⟩ := Group.IsFinitelyPresented.out (G := G)
  choose w hw using (onto (ι := Fin n))
  refine ⟨Fin n,inferInstance,f,w '' S,hf,re_finite _ (hS.image w),?_⟩
  rw [Set.image_image]
  simpa only [hw,Set.image_id'] using hker.symm

end Relators
end WP
end
end FreeCenter
