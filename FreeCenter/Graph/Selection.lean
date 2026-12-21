module

public import FreeCenter.Graph.Result
public import Mathlib.SetTheory.Cardinal.Continuum

/-! Discard the countably many r.e. inputs and select a continuum
of representatives modulo a countable-fiber equivalence relation.
See `cor:continuum` and lines 254–257. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Graph


open Cardinal Encodable Nat.Partrec.Code

def Enumerable (S : Set ℕ) := REPred (· ∈ S)
abbrev Index := {S : Set ℕ // ¬ Enumerable S}

theorem countable_RE : Countable {S : Set ℕ // Enumerable S} := by
  let f (c : Nat.Partrec.Code) := {n : ℕ | encode () ∈ c.eval (encode n)}
  apply Set.Countable.to_subtype (s := {S | Enumerable S})
  apply (Set.countable_range f).mono
  intro S h
  obtain ⟨c,hc⟩ := exists_code.mp (show REPred (· ∈ S) from h)
  refine ⟨c,?_⟩
  ext n
  have hx : ∃ t : Unit, encode t = 0 := ⟨(),rfl⟩
  simp [f,hc,hx]

theorem many : 𝔠 ≤ #Index := by
  classical
  have he := mk_congr (Equiv.sumCompl Enumerable)
  rw [mk_sum,lift_id,lift_id,mk_set_nat] at he
  have h := he.ge.trans (add_le_max _ _)
  rw [le_max_iff,le_max_iff] at h
  have := countable_RE
  exact (h.resolve_right aleph0_lt_continuum.not_ge).resolve_left
    (not_le_of_gt (mk_le_aleph0.trans_lt aleph0_lt_continuum))

theorem select (e : Setoid Index)
    (hc : ∀ i, Set.Countable {j | e j i}) :
    ∃ a : Set ℕ → Index, ∀ i j, e (a i) (a j) → i = j := by
  classical
  let π := Quotient.mk e
  have h (q : Quotient e) : Countable {i // π i = q} := by
    apply Set.Countable.to_subtype (s := {i | π i = q})
    apply (hc q.out).mono
    exact fun _ he => Quotient.exact (Eq.trans he q.out_eq.symm)
  choose c hi using fun q => Countable.exists_injective_nat {i // π i = q}
  let g (i : Index) := (π i,c (π i) ⟨i,rfl⟩)
  have hg : Function.Injective g := by
    intro i j he
    have hu := Prod.mk.inj he
    have hf (q : Quotient e) (h : π i = q) :
        c (π i) ⟨i,rfl⟩ = c q ⟨i,h⟩ := by subst q; rfl
    have hi' := hi (π j) ((hf _ hu.1).symm.trans hu.2)
    exact congrArg Subtype.val hi'
  have hcard := many.trans (mk_le_of_injective hg)
  rw [mk_prod,lift_id,lift_id,mk_nat] at hcard
  have hbig := hcard.trans (mul_le_max _ _)
  rw [max_assoc,max_self,le_max_iff] at hbig
  have hm := hbig.resolve_right aleph0_lt_continuum.not_ge
  rw [← mk_set_nat,le_def] at hm
  obtain ⟨a⟩ := hm
  refine ⟨fun i => (a i).out,fun i j he => a.injective ?_⟩
  exact (a i).out_eq.symm.trans ((Quotient.sound he).trans (a j).out_eq)


open Relation

/-- Two countable-fiber isomorphism relations can be avoided at
once, even if neither implies the other. -/
theorem avoid (r : Index → Index → Prop) (hs : ∀ i j, r i j → r j i)
    (hc : ∀ i, Set.Countable {j | r i j}) :
    ∃ a : Set ℕ → Index, ∀ i j, r (a i) (a j) → i = j := by
  let _ : Std.Symm r := ⟨hs⟩
  let e : Setoid Index :=
    ⟨ReflTransGen r,⟨fun _ => .refl,fun h => ReflTransGen.stdSymm.symm _ _ h,
      fun h h' => h.trans h'⟩⟩
  have he (i) : Set.Countable {j | e j i} := by
    let V : ℕ → Set Index := Nat.rec {i} (fun _ s => ⋃ x ∈ s, {y | r x y})
    have hV (n : ℕ) : (V n).Countable := by
      induction n with
      | zero => exact Set.countable_singleton _
      | succ n ih => exact ih.biUnion (fun x _ => hc x)
    refine (Set.countable_iUnion hV).mono ?_
    intro j h
    have hij : ReflTransGen r i j := e.iseqv.symm h
    clear h
    induction hij with
    | refl => exact Set.mem_iUnion.mpr ⟨0,rfl⟩
    | @tail x y h hxy ih =>
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ih
      exact Set.mem_iUnion.mpr ⟨n+1,Set.mem_iUnion₂.mpr ⟨x,hn,hxy⟩⟩
  obtain ⟨a,ha⟩ := select e he
  exact ⟨a,fun i j h => ha i j (ReflTransGen.single h)⟩

end Graph
end
end FreeCenter
