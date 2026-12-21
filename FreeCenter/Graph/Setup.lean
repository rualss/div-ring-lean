module

public import FreeCenter.Graph.Diagram

/-! Supply the graph conditions with the actual coefficients of K,
before the simultaneous recursion. See `aux:shifts`, `thm:graph`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


theorem nonscalar_map {k E D : Type*} [Field k] [DivisionRing E] [DivisionRing D]
    [Algebra k E] [Algebra k D] (i : E →ₐ[k] D) {x : E}
    (hx : x ∉ (algebraMap k E).fieldRange) : i x ∉ (algebraMap k D).fieldRange := by
  rintro ⟨a,ha⟩
  exact hx (RingHom.mem_fieldRange.mpr ⟨a,i.toRingHom.injective ((i.commutes a).trans ha)⟩)

namespace Initial

open SkewGroup FreeAction

attribute [local instance] onRows onFirst onLetters onLetters_comm

variable {k C G α : Type*} [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α] (T : Tower (rho k C G α))


local instance : Algebra k (point T).E := (point T).algE

include T in
/-- A nontrivial shift is nonscalar, as detected on a moved basis
letter. -/
theorem z0_nonscalar (g : G) (a : α) (ha : g • a ≠ a) :
    (z0 k C G α g : CoeffField k C G α) ∉ (algebraMap k (CoeffField k C G α)).fieldRange := by
  rintro ⟨t,ht⟩
  have hc : Commute (z0 k C G α g) (r0 T (FreeGroup.of a)) := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,← ht,Algebra.commutes]
  have he := (move_r0 T g a).symm.trans hc.mul_inv_cancel
  exact ha ((r0_free T id Function.injective_id).distinct.1 (congrArg Units.val he))

/-- The shift conjugator of line 1229, before taking the interval limit. -/
theorem move_sequence [Countable C] [Countable G] [Countable α] (p : ℤ → α)
    (hp : Function.Injective p) :
    ∃ (R : Piece.Ext (point T)) (u : R.Q.Dˣ), R.Q.G.Even u ∧
      ∀ n : ℤ, MulAut.conj u (umap R.i.d (umap (coeff T) (r0 T (FreeGroup.of (p n))))) =
        umap R.i.d (umap (coeff T) (r0 T (FreeGroup.of (p (n+1))))) := by
  have : Countable (point T).E := point_countable T
  have he (x : CoeffField k C G α) : T.H.Even (coeff T x) := K_even T (range_self (coeff T) _)
  exact Piece.extend_shift (P := point T) (i := (coeff T).comp (originalC k C G α))
    (fun _ => he _) _ (fun _ => he _)
    ((freeLetters_map_iff (coeff T) _ _).mpr (r0_free T p hp))

end Initial

namespace Graph

variable {k : Type v} [Field k] {C : Type z} [DivisionRing C] [Algebra k C] (S : Set ℕ)

/-- The graph data used after the choice of a completed model. -/
structure Data (M : Model.{u,v,z} k C) where
  p : Side → M.Eˣ
  q : Side → M.Eˣ
  fixedP : ∀ i, M.L.σ (p i) = p i
  fixedQ : ∀ j, M.L.σ (q j) = q j
  edgeWord : ∀ i j, edge S i j → ∃ a : M.ι, M.L.r a = (p i)⁻¹*q j
  nonedge : ∀ i j, ¬edge S i j → ∃ g : M.Eˣ,
    (g : M.E) ∉ (algebraMap k M.E).fieldRange ∧ M.L.σ g = g ∧
      Commute g (p i) ∧ Commute g (q j) ∧ Commute M.root.y (umap M.L.B₀.inc g)
  motion : ∃ w : M.Eˣ, ∀ n : ℤ, MulAut.conj w (p (seq n)) = p (seq (n+1))

open Initial SkewGroup FreeAction

attribute [local instance] action onRows onFirst onLetters onLetters_comm

theorem admissible {i j : Side} (h : ¬edge S i j) :
    ∃ g : Lambda S, g • left S i = left S i ∧ g • right S j = right S j ∧
      g • old S 0 ≠ old S 0 := by
  let p : Nonedge S := ⟨(i,j),h⟩
  refine ⟨shift p,(left_fixed ..).mpr (shift_mem _ (Or.inl rfl)),
    (right_fixed ..).mpr (shift_mem _ (Or.inr rfl)),?_⟩
  change move S _ _ ≠ _
  simp [move,old,shift_ne]


/-- Simultaneous construction of `thm:graph`. In particular the
shift of the entire specified sequence is a single conjugation, not
a separate finite choice for each index. -/
theorem build (k : Type v) (C : Type z) [Field k] [DivisionRing C] [Algebra k C] [Countable C] :
    ∃ M : Model.{max v z,v,z,0} k C, M.Scheduled ∧ Nonempty (Data S M) := by
  let _ := free S
  let _ := uniqueProds_of_free (Lambda S)
  have := countable_alphabet S
  let T := initialTower k C (Lambda S) (Alphabet S)
  let A := start T (words S) (representatives S)
  have : Countable A.P.E := point_countable T
  have hp : Function.Injective (left S ∘ seq) :=
    (left_inj S).comp Sum.inl_injective
  obtain ⟨R,u,hu,hu'⟩ := move_sequence T _ hp
  obtain ⟨m⟩ := Start.complete.{z,v,0} A R
  obtain ⟨F,hF,_⟩ := full_root T (words S) (representatives S) m.j m.L
  let B := CoeffField k C (Lambda S) (Alphabet S)
  let c : C →ₐ[k] A.M.E := originalC k C (Lambda S) (Alphabet S)
  let M : Model.{max v z,v,z,0} k C :=
    ⟨Labels S,A.extend m.j,m.seq.toIntervalChain,m.L,F,m.L.base.comp c,fun a => m.L.fixed_base (c a)⟩
  let a : B →ₐ[k] M.E := m.L.base
  let p (x : Alphabet S) := umap a (r0 T (FreeGroup.of x))
  let f := (m.L.atZero.comp m.j).d
  have hbase (x : Bˣ) : umap m.L.B₀.inc (umap a x) = umap f (umap (coeff T) x) := by
    apply Units.ext
    have hh := (m.L.atZero.comp m.j).inc ((baseArrow T).e x)
    exact hh.symm.trans (congrArg f (baseArrow_even T x))
  have hs (x : Bˣ) : M.L.σ (umap a x) = umap a x := m.L.fixed_base _
  refine ⟨M,⟨m.seq,rfl⟩,⟨⟨fun i => p (left S i),fun j => p (right S j),
    fun _ => hs _,fun _ => hs _,?_,?_,?_⟩⟩⟩
  · intro i j he
    refine ⟨Sum.inl (⟨(i,j),he⟩ : Edge S),?_⟩
    change umap a (r0 T (pairWord S i j)) = _
    rw [pairWord,map_mul,map_inv,map_mul,map_inv]
  · intro i j h
    obtain ⟨g,hl,hr,ho⟩ := admissible S h
    let z := z0 k C (Lambda S) (Alphabet S) g
    have hm (x : Alphabet S) (h : g • x = x) : Commute (umap a z) (p x) := by
      have hh := move_r0 T g x
      rw [h,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hh
      exact (show Commute z (r0 T (FreeGroup.of x)) from hh).map (umap a)
    refine ⟨umap a z,nonscalar_map a (z0_nonscalar T g _ ho),hs z,hm _ hl,hm _ hr,?_⟩
    change Commute F.y (umap m.L.B₀.inc (umap a z))
    rw [hF,hbase]
    exact (z0_y T g).map (umap f)
  · obtain ⟨w,hw⟩ := m.L.B₀.unit_pull (x := umap m.diagram.d u) (m.diagram.graded.even hu)
    refine ⟨w,fun n => ?_⟩
    have hcomm (x) : umap m.diagram.d (umap R.i.d x) = umap f x := Units.ext (m.commutes _)
    have hh := congrArg (umap m.diagram.d) (hu' n)
    rw [umap_conj,hcomm,hcomm] at hh
    apply umap_injective m.L.B₀.inc
    change umap m.L.B₀.inc (MulAut.conj w (umap a _)) = umap m.L.B₀.inc (umap a _)
    rw [umap_conj,hw,hbase,hbase]
    exact hh

end Graph
end
end FreeCenter
