module

public import FreeCenter.Results

/-! A nonvacuity check on the extra hypothesis in `thm:conj`
(lines 198–203). Every EC division ring over k contains a k-copy
of each finite-dimensional division k-algebra. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} {C : Type w} [Field k] [DivisionRing C] [Algebra k C]
namespace FiniteTable

open Module Term

variable {V P W : Type*} [DivisionRing V] [Algebra k V] [DivisionRing P] [Algebra k P]
  [DivisionRing W] [Algebra k W] {n : ℕ} (b : Basis (Fin n) k P)

/-- Express a linear combination by one ring term, for evaluation
both in V and in an arbitrary extension W over k. -/
theorem combination (i : V →ₐ[k] W) (p : P) :
    ∃ t : Term V (Fin n), (∀ x, eval (RingHom.id _) x t = b.constr k x p) ∧
      ∀ y, eval i.toRingHom y t = b.constr k y p := by
  have hp : p ∈ Submodule.span k (Set.range b) := b.span_eq.symm ▸ Submodule.mem_top
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j,rfl⟩ := hp
    exact ⟨var j,fun _ => (b.constr_basis ..).symm,fun _ => (b.constr_basis ..).symm⟩
  | zero =>
    exact ⟨0,fun _ => (map_zero _).symm,fun _ => (map_zero _).symm⟩
  | add p q _ _ hp hq =>
    obtain ⟨s,h,h'⟩ := hp
    obtain ⟨t,l,l'⟩ := hq
    exact ⟨s+t,fun x => by rw [eval_add,h,l,map_add],
      fun y => by rw [eval_add,h',l',map_add]⟩
  | smul a p _ hp =>
    obtain ⟨t,h,h'⟩ := hp
    refine ⟨param (algebraMap k V a) * t,fun x => ?_,fun y => ?_⟩
    · rw [eval_mul,eval_param,RingHom.id_apply,h,map_smul,Algebra.smul_def]
    rw [eval_mul,eval_param,h',map_smul,Algebra.smul_def]
    exact congrArg (· * _) (i.commutes a)

/-- The products on a basis determine multiplication on the whole
space by bilinearity. -/
theorem multiplicative (f : P →ₗ[k] V) (h : ∀ i j, f (b i * b j) = f (b i) * f (b j))
    (p q : P) : f (p*q) = f p * f q := by
  have hh (i : Fin n) : f.comp (LinearMap.mulLeft k (b i)) =
      (LinearMap.mulLeft k (f (b i))).comp f := b.ext (h i)
  have he : f.comp (LinearMap.mulRight k q) =
      (LinearMap.mulRight k (f q)).comp f := b.ext fun i => LinearMap.congr_fun (hh i) q
  exact LinearMap.congr_fun he p

include b in
theorem transfer (h : EC k V) (i : V →ₐ[k] W) (j : P →ₐ[k] W) : Nonempty (P →ₐ[k] V) := by
  choose t ht ht' using combination b i
  let F (d : Fin n × Fin n) : Term V (Fin n) × Term V (Fin n) := (t (b d.1 * b d.2),var d.1 * var d.2)
  let A : System V (Fin n) :=
    ⟨insert (t 1,1) (Set.range F),∅,(Set.finite_range _).insert _,Set.finite_empty⟩
  let y := j ∘ b
  have he : b.constr k y = j.toLinearMap := b.ext fun d => b.constr_basis _ _ d
  have hs : A.Solved i.toRingHom y := by
    refine ⟨?_,fun _ hn => hn.elim⟩
    rintro _ (rfl|⟨⟨a,c⟩,rfl⟩)
    · change eval _ y (t 1) = 1
      rw [ht',he]; exact map_one j
    · change eval _ y (t (b a * b c)) = j (b a) * j (b c)
      rw [ht',he]; exact map_mul j _ _
  obtain ⟨x,hx,_⟩ := h.transfer _ (centralOver_algHom i) A y hs
  have h₁ : b.constr k x 1 = 1 := (ht _ _).symm.trans (hx (t 1,1) (Set.mem_insert _ _))
  refine ⟨AlgHom.ofLinearMap _ h₁ (multiplicative b _ ?_)⟩
  intro a c
  rw [b.constr_basis,b.constr_basis,← ht]
  exact hx _ (Or.inr ⟨(a,c),rfl⟩)

end FiniteTable

theorem EC.copies {V : Type u} [DivisionRing V] [Algebra k V] (h : EC k V) :
    Copies.{v,z,u} k V := by
  intro P _ _ _
  obtain ⟨W,_,_,i,j,_⟩ := Amalgam.amalgamate (Algebra.ofId k V) (Algebra.ofId k P)
  exact FiniteTable.transfer (Module.finBasis k P) h i j


/-- The extra premise of `thm:conj` is attainable with countably
many elements over every permitted initial C. -/
theorem copy_extension (k : Type v) (C : Type w) [Field k] [DivisionRing C] [Algebra k C]
    [Countable C] :
    ∃ (B : Type (max v w)) (_ : DivisionRing B) (_ : Algebra k B) (i : C →ₐ[k] B),
      Function.Injective i ∧ Countable B ∧ EC k B ∧ Copies.{v,z,max v w} k B := by
  obtain ⟨M⟩ := Initial.build k C
  have he : EC k M.E := M.main.ec.1
  exact ⟨M.E,inferInstance,inferInstance,M.c,M.c.toRingHom.injective,M.L.countable₀,he,he.copies⟩

end
end FreeCenter
