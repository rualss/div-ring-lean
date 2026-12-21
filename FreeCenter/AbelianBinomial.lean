module

public import FreeCenter.AbelianStages
public import Mathlib.RingTheory.Binomial

/-! Specialization for the free abelian skew rings of
`lem:coeff` and `aux:fractions`. Integer weights separate any
finite support. Binomial coefficients give higher coefficients
at the identity, including in positive characteristic. -/

@[expose] public section

namespace FreeCenter.SkewGroup

namespace Binomial

noncomputable section

open SkewMonoidAlgebra

variable {V : Type*} [AddCommGroup V] [Module.Free ℤ V]

theorem avoid (s : Finset V) : ∃ f : V →ₗ[ℤ] ℤ, ∀ x ∈ s, x ≠ 0 → f x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases hx : x = 0
    · exact ⟨f,by simpa [hx] using hf⟩
    let b := Module.Free.chooseBasis ℤ V
    have he : ∃ t, b.coord t x ≠ 0 := by
      by_contra! h
      exact hx (b.ext_elem (fun t => by rw [map_zero]; exact h t))
    obtain ⟨t,ht⟩ := he
    let g := b.coord t
    let bad := fun y : V => {n : ℤ | y ≠ 0 ∧ f y + n * g y = 0}
    have hbad (y) (hy : y ∈ insert x s) : (bad y).Finite := by
      apply Set.Subsingleton.finite
      rintro n ⟨hn,en⟩ m ⟨_,em⟩
      have hgy : g y ≠ 0 := by
        intro h
        rcases Finset.mem_insert.mp hy with rfl|hs
        · exact ht h
        · exact hf y hs hn (by simpa [h] using en)
      exact mul_right_cancel₀ hgy (add_left_cancel (en.trans em.symm))
    obtain ⟨n,hn⟩ := ((insert x s).finite_toSet.biUnion (t := bad) hbad).exists_notMem
    refine ⟨f + n • g,fun y hy hy' eq => hn (Set.mem_iUnion₂.mpr ⟨y,hy,hy',?_⟩)⟩
    simpa [smul_eq_mul] using eq

variable {G A D : Type*} [CommGroup G] [DivisionRing A] [DivisionRing D]
  [MulSemiringAction G A]

abbrev Weight (G : Type*) [CommGroup G] := Additive G →ₗ[ℤ] ℤ

theorem separates [Module.Free ℤ (Additive G)] (s : Finset G) :
    ∃ f : Weight G, Set.InjOn (fun g => f (.ofMul g)) s := by
  classical
  obtain ⟨f,hf⟩ := avoid (Finset.image₂ (fun x y : G => Additive.ofMul x - .ofMul y) s s)
  refine ⟨f,fun x hx y hy he => ?_⟩
  by_contra hn
  apply hf _ (Finset.mem_image₂.mpr ⟨x,hx,y,hy,rfl⟩) (sub_ne_zero.mpr hn)
  rw [map_sub]
  exact sub_eq_zero.mpr he

local notation "R" => SkewMonoidAlgebra A G

variable (f : Weight G) (j : SkewMonoidAlgebra A G →+* D)

def coeffAt (t : ℤ) (n : ℕ) : R →+ D :=
  (Finsupp.liftAddHom (fun a : G =>
    Ring.choose (f (.ofMul a) + t) n • (j.toAddMonoidHom.comp (singleAddHom a)))).comp
      coeffAddEquiv.toAddMonoidHom

theorem on_single (t : ℤ) (n : ℕ) (g : G) (x : A) :
    coeffAt f j t n (single g x) = Ring.choose (f (.ofMul g) + t) n • j (single g x) := by
  rw [coeffAt,AddMonoidHom.comp_apply]
  change Finsupp.liftAddHom _ (Finsupp.single g x) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem start (t : ℤ) (a : R) : coeffAt f j t 0 a = j a := by
  induction a using SkewMonoidAlgebra.induction_on' with
  | single g a => rw [on_single,Ring.choose_zero_right,one_smul]
  | add _ _ h h' => rw [map_add,h,h',map_add]


theorem convolution (t : ℤ) (n : ℕ) (a b : R) :
    coeffAt f j t n (a*b) =
      ∑ r ∈ Finset.range (n+1), coeffAt f j t r a * coeffAt f j 0 (n-r) b := by
  induction a using SkewMonoidAlgebra.induction_on' with
  | add a a' h h' =>
    simp only [add_mul,map_add,h,h',Finset.sum_add_distrib]
  | single g a =>
    induction b using SkewMonoidAlgebra.induction_on' with
    | add b b' h h' =>
      simp only [mul_add,map_add,h,h',Finset.sum_add_distrib]
    | single l b =>
      rw [single_mul_single,on_single,← single_mul_single, map_mul j]
      have he : f (.ofMul (g*l)) + t = (f (.ofMul g)+t) + f (.ofMul l) := by
        change f (.ofMul g + .ofMul l) + t = _
        rw [map_add,add_right_comm]
      rw [he,Ring.add_choose_eq n (Commute.all _ _),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro r _
      rw [on_single,on_single,add_zero,smul_mul_smul_comm]

theorem formula (t : ℤ) (n : ℕ) (a : R) :
    coeffAt f j t n a = ∑ g ∈ a.support,
      Ring.choose (f (.ofMul g) + t) n • j (single g (a.coeff g)) := by
  have he : ∑ g ∈ a.support, single g (a.coeff g) = a := sum_single a.coeff
  nth_rw 1 [← he]
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun g _ => on_single f j t n g _


/-- Nonzero coefficients can survive in the target even when j
has a nontrivial kernel. Choose a weight with a unique highest
term and translate its range to the natural numbers. -/
theorem detect [Module.Free ℤ (Additive G)] (a : R) (ha : a ≠ 0) :
    ∃ (f : Weight G) (t : ℤ) (n : ℕ), coeffAt f j t n a ≠ 0 := by
  classical
  have hn := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp ha)
  obtain ⟨f,hf⟩ := separates a.support
  let v (g : G) := f (.ofMul g)
  obtain ⟨b,hb,hlo⟩ := a.support.exists_min_image v hn
  obtain ⟨g,hg,hhi⟩ := a.support.exists_max_image v hn
  let n := (v g - v b).toNat
  have hh (l) (hl : l ∈ a.support) :
      f (.ofMul l) + -v b = ((v l - v b).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hlo l hl)),sub_eq_add_neg]
  refine ⟨f,-v b,n,?_⟩
  rw [formula,Finset.sum_eq_single_of_mem g hg]
  · rw [hh g hg,Ring.choose_natCast,show (v g - v b).toNat = n from rfl,
      Nat.choose_self,Nat.cast_one,one_smul,single_image]
    exact mul_ne_zero ((map_ne_zero_iff _ (constants j).injective).mpr
      (mem_support_iff.mp hg)) (shifts j g).ne_zero
  intro l hl hne
  have hlt : v l < v g := lt_of_le_of_ne (hhi l hl) (fun h => hne (hf hl hg h))
  have hl' : (v l-v b).toNat < n := by
    have := hlo l hl
    unfold n
    omega
  rw [hh l hl,Ring.choose_natCast,Nat.choose_eq_zero_of_lt hl',Nat.cast_zero,zero_smul]


open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (SkewMonoidAlgebra A G)}

/-- For a row in the kernel, every weighted image vanishes.
The coefficient of order n is the only term still unknown at
the nth step, and multiplies the original evaluated matrix. -/
theorem zero_on_kernel (hu : IsUnit (M.map j)) (t : ℤ)
    {p : ι → R} (hp : p ᵥ* M = 0) (n : ℕ) :
    (coeffAt f j t n) ∘ p = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply Matrix.vecMul_injective_of_isUnit hu
    dsimp only
    rw [zero_vecMul]
    funext l
    have hh := congrArg (coeffAt f j t n) (congrFun hp l)
    change coeffAt f j t n (∑ i, p i * M i l) = coeffAt f j t n 0 at hh
    rw [_root_.map_sum,map_zero] at hh
    simp_rw [convolution] at hh
    rw [Finset.sum_comm,Finset.sum_range_succ] at hh
    have h₀ : (∑ r ∈ Finset.range n, ∑ i, coeffAt f j t r (p i) *
        coeffAt f j 0 (n-r) (M i l)) = 0 := by
      refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun i _ => ?_
      have he : coeffAt f j t r (p i) = 0 := congrFun (ih r (Finset.mem_range.mp hr)) i
      rw [he,zero_mul]
    simp only [h₀,zero_add,Nat.sub_self,start] at hh
    exact hh

theorem kernel [Module.Free ℤ (Additive G)] (hu : IsUnit (M.map j))
    {p : ι → R} (hp : p ᵥ* M = 0) : p = 0 := by
  funext l
  change p l = 0
  by_contra hn
  obtain ⟨f,t,n,hd⟩ := detect j (p l) hn
  exact hd (congrFun (zero_on_kernel f j hu t hp n) l)

end
end Binomial
end FreeCenter.SkewGroup
