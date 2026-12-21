module

public import FreeCenter.Density.Open

/-! Independent approximation of a series and its reflected
coordinate, `lem:density`(a). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


open Filter Topology

namespace Series

def trunc (x : T.Series) (m : ℤ) : T.Q :=
  ∑ n ∈ Finset.Ico (ord x) m, T.baseQ (coeff T x n) * T.tQ ^ n

theorem trunc_bound (x : T.Series) (m : ℤ) :
    AtLeast m (embed T (trunc T x m) - x) := by
  intro n hn
  rw [coeff_sub,sub_eq_zero,trunc,map_sum]
  change entry T n (∑ i ∈ Finset.Ico _ _, _) = _
  rw [map_sum]
  change (∑ i ∈ Finset.Ico (ord x) m, coeff T (embed T _) n) = _
  simp only [embed_single,coeff_single]
  rw [Finset.sum_ite_eq]
  split
  · rfl
  · next h =>
      rw [Finset.mem_Ico] at h
      exact (ord_bound x n (by omega)).symm

theorem dense : DenseRange (embed T) := by
  intro x
  have ht : Tendsto (fun m => embed T (trunc T x m)) atTop (𝓝 x) := by
    apply converges.mpr
    intro m
    filter_upwards [eventually_ge_atTop m] with i hi
    exact (trunc_bound T x i).mono hi
  exact mem_closure_of_tendsto ht (Eventually.of_forall (fun n => ⟨_,rfl⟩))

theorem t_small : Tendsto (fun n : ℤ => embed T (T.tQ ^ n)) atTop (𝓝 0) := by
  apply converges.mpr
  intro m
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [sub_zero,map_zpow₀,embed_t,power]
  exact (single_bound T n 1).mono hn

def approx (a b : T.Q) (n : ℤ) := (a+b*T.tQ^n)*(1+T.tQ^n)⁻¹

theorem reflected (a b : T.Q) (n : ℤ) :
    T.τQ (approx T a b n) = approx T (T.τQ b) (T.τQ a) n := by
  have h := zpow_ne_zero n T.tQ_ne
  rw [approx,map_mul,map_add,map_mul,map_zpow₀,τQ_t,inv_zpow,map_inv₀,map_add,map_one,
    map_zpow₀,τQ_t,inv_zpow]
  let r := T.tQ^n
  have he (x y : T.Q) : x+y*r⁻¹ = (y+x*r)*r⁻¹ := by
    rw [add_mul,mul_inv_cancel_right₀ h,add_comm]
  rw [he,show (1:T.Q)+r⁻¹ = (1+r)*r⁻¹ by simpa using he 1 1,
    mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right₀ h]
  rfl

theorem approx_limit (a b : T.Q) :
    Tendsto (fun n => embed T (approx T a b n)) atTop (𝓝 (embed T a)) := by
  have h := ((tendsto_const_nhds (x := embed T a)).add
    ((tendsto_const_nhds (x := embed T b)).mul (t_small T))).mul
    (((tendsto_const_nhds (x := (1 : T.Series))).add (t_small T)).inv₀ (by simp))
  simpa only [approx,map_mul,map_add,map_inv₀,map_one,mul_zero,add_zero,inv_one,mul_one] using h

def pair (q : T.Q) := (embed T q,embed T (T.τQ q))

theorem dense_pair : DenseRange (pair T) := by
  intro x
  apply ((dense T).prodMap (dense T)).induction_on (p := fun z => z ∈ closure (Set.range (pair T)))
    x isClosed_closure
  rintro ⟨a,b⟩
  let c := T.τQ.symm b
  have ht := (approx_limit T a c).prodMk_nhds (approx_limit T (T.τQ c) (T.τQ a))
  have he : T.τQ c = b := T.τQ.apply_symm_apply _
  simp only [he] at ht
  exact mem_closure_of_tendsto ht (Eventually.of_forall (fun n => ⟨approx T a c n,by simp [pair,reflected,he]⟩))


end Series

open Series Plane

def assemble (x : (T.Series × T.Series) × T.Series × T.Series) : Mat T.Series :=
  !![x.1.1,x.2.1;x.2.2 * embed T T.cQ,x.1.2]

theorem assemble_continuous : Continuous T.assemble := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [assemble] <;> fun_prop

theorem assemble_surj : Function.Surjective T.assemble := by
  intro A
  have hc : embed T T.cQ ≠ 0 := (map_ne_zero_iff _ (embed T).injective).mpr T.cQ_ne
  refine ⟨((A 0 0,A 1 1),A 0 1,A 1 0*(embed T T.cQ)⁻¹),?_⟩
  simp only [assemble,inv_mul_cancel_right₀ hc]
  exact (Matrix.eta_fin_two A).symm

theorem dense_matrix : DenseRange T.matrix := by
  have h := T.assemble_surj.denseRange.comp ((dense_pair T).prodMap (dense_pair T))
    T.assemble_continuous
  let f (z : T.Q × T.Q) := (z.1 : T.D)+(z.2 : T.D)*T.sD
  have he : T.matrix ∘ f = T.assemble ∘ Prod.map (pair T) (pair T) := by
    funext z
    change T.mat _ = _
    unfold f
    rw [T.mat_formula]
    simp [assemble,Series.pair]
  exact DenseRange.of_comp (g := f) (he.symm ▸ h)

theorem dense_units : DenseRange T.matrixUnits := by
  apply dense_iff_inter_open.mpr
  intro U hu hn
  obtain ⟨a,g,hg,he⟩ := T.dense_matrix.exists_mem_open
    (open_val.isOpenMap _ hu) (hn.image _)
  have ha : a ≠ 0 := fun h => g.ne_zero (he.trans (by rw [h,map_zero]))
  exact ⟨g,hg,Units.mk0 a ha,Units.ext he.symm⟩

end Twins
end
end FreeCenter
