module

public import FreeCenter.Recovery.Sigma
public import FreeCenter.FreePair

/-! Simultaneous realizations for the single auxiliary variable
used in `lem:uce`, `lem:oneplus` and `prop:additive`. Different
conjugators can first be constructed in different extensions. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

open scoped commutatorElement

variable {V : Type u} [DivisionRing V] {k : Type v} [Field k] [Algebra k V]


namespace Diagram

open FirstOrder

variable {J I : Type} {W : Type*} [DivisionRing W]

def Possible (k : Type v) [Field k] [Algebra k V] (a b : J → V) : Prop :=
  ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra k D)
    (i : V →ₐ[k] D) (p : Dˣ), ∀ j, ad p (i (a j)) = i (b j)

theorem combine [Finite I] (a b : I → J → V)
    (h : ∀ l, Possible k (a l) (b l)) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra k D)
      (i : V →ₐ[k] D) (p : I → Dˣ), ∀ l j, ad (p l) (i (a l j)) = i (b l j) := by
  classical
  have he (S : Set I) (hs : S.Finite) :
      ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra k D)
        (i : V →ₐ[k] D) (p : I → Dˣ), ∀ l ∈ S, ∀ j, ad (p l) (i (a l j)) = i (b l j) := by
    induction S,hs using Set.Finite.induction_on with
    | empty => exact ⟨V,inferInstance,inferInstance,AlgHom.id _ _,fun _ => 1,by simp⟩
    | @insert l S hl _ ih =>
      obtain ⟨D,_,_,i,p,hp⟩ := ih
      obtain ⟨E,_,_,f,q,hq⟩ := h l
      obtain ⟨M,_,_,r,s,hr,_⟩ := Amalgam.amalgamate i f
      refine ⟨M,inferInstance,inferInstance,r.comp i,
        fun t => if t = l then Units.map s.toRingHom.toMonoidHom q
          else Units.map r.toRingHom.toMonoidHom (p t),?_⟩
      intro t ht j
      dsimp only
      split
      · next h =>
        subst t
        rw [hr,AlgHom.comp_apply,AlgHom.comp_apply,← ad_map,hq]
      next hn =>
        rw [AlgHom.comp_apply,AlgHom.comp_apply,← ad_map,hp _ (ht.resolve_left hn)]
  obtain ⟨D,_,_,i,p,hp⟩ := he Set.univ Set.finite_univ
  exact ⟨D,inferInstance,inferInstance,i,p,fun t => hp _ (Set.mem_univ t)⟩

abbrev Expr (V : Type*) := FreeCenter.Term V Unit

def plug (i : V →+* W) (x : W) := FreeCenter.Term.eval i (fun _ : Unit => x)

def enlarge (I : Type) (t : Expr V) : FreeCenter.Term V (Option I) :=
  t.relabel (Sum.map id (fun _ => none))

theorem plug_enlarge (i : V →+* W) (y : Option I → W) (t : Expr V) :
    FreeCenter.Term.eval i y (enlarge I t) = plug i (y none) t := by
  let _ := FirstOrder.Ring.compatibleRingOfRing W
  have he : Sum.elim (⇑i) y ∘ (Sum.map id (fun _ : Unit => none)) =
      Sum.elim (⇑i) (fun _ => y none) := by funext a; cases a <;> rfl
  unfold plug FreeCenter.Term.eval enlarge
  rw [Language.Term.realize_relabel,he]

open FreeCenter.Term

def system [Finite I] [Finite J] (a b : I → J → Expr V)
    (C : Set (Expr V × Expr V)) (hc : C.Finite) : System V (Option I) :=
  let e (z : I × J) := (var (some z.1) * enlarge I (a z.1 z.2),
    enlarge I (b z.1 z.2) * var (some z.1))
  let p (z : Expr V × Expr V) := (enlarge I z.1,enlarge I z.2)
  let n (j : Option I) : FreeCenter.Term V (Option I) × FreeCenter.Term V (Option I) :=
    (var j,0)
  ⟨Set.range e ∪ p '' C,Set.range n,(Set.finite_range _).union (hc.image _),Set.finite_range _⟩

theorem solved [Finite I] [Finite J] (a b : I → J → Expr V)
    (C : Set (Expr V × Expr V)) (hc : C.Finite) (i : V →+* W) (y : Option I → W) :
    (system a b C hc).Solved i y ↔
      (∀ l j, y (some l) * plug i (y none) (a l j) = plug i (y none) (b l j) * y (some l)) ∧
      (∀ e ∈ C, plug i (y none) e.1 = plug i (y none) e.2) ∧ ∀ j, y j ≠ 0 := by
  simp only [System.Solved,system,Set.forall_mem_union,Set.forall_mem_range,Set.forall_mem_image,
    Prod.forall,eval_mul,eval_var,plug_enlarge,eval_zero,and_assoc]

end Diagram

open Diagram

theorem EC.auxiliary (h : EC k V) {W : Type*} [DivisionRing W] [Algebra k W]
    (i : V →ₐ[k] W) {z : W} (hz : z ≠ 0) {I J : Type} [Finite I] [Finite J]
    (a b : I → J → Expr V) (C : Set (Expr V × Expr V)) (hc : C.Finite)
    (hs : ∀ e ∈ C, plug i.toRingHom z e.1 = plug i.toRingHom z e.2)
    (hp : ∀ l, Possible k (plug i.toRingHom z ∘ a l) (plug i.toRingHom z ∘ b l)) :
    ∃ x : Vˣ, (∀ e ∈ C, plug (RingHom.id V) x e.1 = plug (RingHom.id V) x e.2) ∧
      ∀ l, ∃ p : Vˣ, ∀ j, ad p (plug (RingHom.id V) x (a l j)) = plug (RingHom.id V) x (b l j) := by
  obtain ⟨D,_,_,r,p,he⟩ := combine _ _ hp
  let y := fun t : Option I => t.elim (r z) (fun l => (p l : D))
  have happ (t : Expr V) :
      plug (r.comp i).toRingHom (y none) t = r (plug i.toRingHom z t) :=
    Term.eval_comp _ _ _ _
  have hw : (system a b C hc).Solved (r.comp i).toRingHom y := by
    rw [solved]
    refine ⟨?_,fun e h => by rw [happ,happ,hs e h],?_⟩
    · intro l j
      rw [happ,happ]
      exact (ad_eq_iff ..).mp (he l j)
    · rintro (_|l)
      · exact (map_ne_zero_iff _ r.toRingHom.injective).mpr hz
      exact (p l).ne_zero
  obtain ⟨u,hu⟩ := h.transfer _ (centralOver_algHom (r.comp i)) _ y hw
  obtain ⟨he,hc',hn⟩ := (solved ..).mp hu
  exact ⟨Units.mk0 _ (hn none),hc',fun l => ⟨Units.mk0 _ (hn (some l)),fun j =>
    (ad_eq_iff ..).mpr (he l j)⟩⟩

end
end FreeCenter
