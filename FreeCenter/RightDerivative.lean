module

public import FreeCenter.LetterRing
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Extracting the last letter in A ∗ₖ k⟨X⟩ for the weak algorithm
(`base:cohn`, `def:free`). We build coefficient operators through the
coproduct property so that they automatically respect the relations. -/

@[expose] public section

namespace FreeCenter.LetterRing

noncomputable section

open Module

variable {k A β : Type*} [Field k] [DivisionRing A] [Algebra k A]
  (b : Basis β k A) (ι : Type*)

local notation "T" => LetterRing k A ι
local notation "M" => (ι × β →₀ T)
local notation "c₀" => coeff k A ι
local notation "X" => letter k A ι

/-- Constant coefficient, obtained by sending every letter to zero. -/
def aug (k A ι : Type*) [Field k] [DivisionRing A] [Algebra k A] :
    LetterRing k A ι →ₐ[k] A := eval (AlgHom.id _ _) (fun _ => 0)

@[simp] theorem aug_coeff (a : A) : aug k A ι (c₀ a) = a := eval_coeff _ _ _
@[simp] theorem aug_letter (j : ι) : aug k A ι (X j) = 0 := eval_letter _ _ _

/-- Coefficient vector belonging to a single final letter. -/
def lastVector (j : ι) : A →ₗ[k] M :=
  b.constr k (fun l => Finsupp.single (j, l) 1)

def diagCoeff (k A ι β : Type*) [Field k] [DivisionRing A] [Algebra k A] :
    A →ₐ[k] Module.End k ((ι × β →₀ LetterRing k A ι) × A) where
  toFun a := LinearMap.prodMap
    (Algebra.lsmul k k (ι × β →₀ LetterRing k A ι) (coeff k A ι a)) (Algebra.lmul k A a)
  map_one' := by
    apply LinearMap.ext
    intro x
    change (coeff k A ι 1 • x.1, 1 * x.2) = x
    rw [map_one, one_smul, one_mul]
  map_zero' := by
    apply LinearMap.ext
    intro x
    change (coeff k A ι 0 • x.1, 0 * x.2) = (0, 0)
    rw [map_zero, zero_smul, zero_mul]
  map_add' a d := by
    apply LinearMap.ext
    intro x
    change (coeff k A ι (a + d) • x.1, (a + d) * x.2) =
      (coeff k A ι a • x.1 + coeff k A ι d • x.1, a * x.2 + d * x.2)
    rw [map_add, add_smul, add_mul]
  map_mul' a d := by
    apply LinearMap.ext
    intro x
    change (coeff k A ι (a * d) • x.1, (a * d) * x.2) =
      (coeff k A ι a • (coeff k A ι d • x.1), a * (d * x.2))
    rw [map_mul, mul_smul, mul_assoc]
  commutes' r := by
    apply LinearMap.ext
    intro x
    change (coeff k A ι (algebraMap k A r) • x.1, algebraMap k A r * x.2) =
      (r • x.1, r • x.2)
    rw [AlgHom.commutes, algebraMap_smul, Algebra.smul_def r x.2]

def action : T →ₐ[k] Module.End k (M × A) :=
  eval (S := Module.End k (M × A)) (diagCoeff k A ι β) fun j =>
    (((Algebra.lsmul k k M) (X j)).coprod (lastVector b ι j)).prod (0 : (M × A) →ₗ[k] A)

/-- For fixed x, the coordinates of δ(x,c) give the prefixes of xc,
indexed by the last letter and final A-basis coefficient. -/
def delta (x : T) (c : A) : M := (action b ι x (0, c)).1

private theorem action_apply (x : T) (m : M) (c : A) :
    action b ι x (m, c) = (x • m + delta b ι x c, aug k A ι x * c) := by
  have left (a : T) (v : M) : action b ι a (v, 0) = (a • v, 0) := by
    induction a using LetterRing.induction generalizing v with
    | const d =>
      rw [action, eval_coeff]
      change (c₀ d • v, d * 0) = _
      rw [mul_zero]
    | var j =>
      rw [action, eval_letter]
      change (X j • v + lastVector b ι j 0, (0 : A)) = _
      rw [map_zero, add_zero]
    | add a d ha hd =>
      rw [map_add, LinearMap.add_apply, ha, hd, add_smul]
      exact Prod.ext rfl (zero_add _)
    | mul a d ha hd => rw [map_mul, mul_apply_eq_comp, hd, ha, mul_smul]
  have right (a : T) (z : M × A) : (action b ι a z).2 = aug k A ι a * z.2 := by
    induction a using LetterRing.induction generalizing z with
    | const d => rw [action, eval_coeff, aug_coeff]; rfl
    | var j => rw [action, eval_letter, aug_letter, zero_mul]; rfl
    | add a d ha hd => rw [map_add, LinearMap.add_apply, Prod.snd_add, ha, hd, map_add, add_mul]
    | mul a d ha hd => rw [map_mul, mul_apply_eq_comp, ha, hd, map_mul, mul_assoc]
  apply Prod.ext
  · have he : (m, c) = (m, (0 : A)) + ((0 : M), c) := by simp
    rw [he, map_add, Prod.fst_add, left]
    rfl
  · exact right x _

@[simp] theorem delta_coeff (a c : A) : delta b ι (c₀ a) c = 0 := by
  rw [delta, action, eval_coeff]
  exact smul_zero (c₀ a)

@[simp] theorem delta_letter (j : ι) (c : A) :
    delta b ι (X j) c = lastVector b ι j c := by
  rw [delta, action, eval_letter]
  change X j • (0 : M) + _ = _
  rw [smul_zero, zero_add]
  rfl

theorem delta_add (x y : T) (c : A) :
    delta b ι (x + y) c = delta b ι x c + delta b ι y c := by
  simp only [delta, map_add, LinearMap.add_apply, Prod.fst_add]

theorem delta_mul (x y : T) (c : A) :
    delta b ι (x * y) c = x • delta b ι y c + delta b ι x (aug k A ι y * c) := by
  unfold delta
  rw [map_mul, mul_apply_eq_comp, action_apply b ι y, smul_zero, zero_add, action_apply b ι x]
  rfl

/-- Reassemble all nonconstant terms by restoring the final letter and
basis coefficient. -/
def assemble : M →ₗ[T] T :=
  Finsupp.linearCombination T (fun p : ι × β => X p.1 * c₀ (b p.2))

theorem assemble_last (j : ι) (c : A) :
    assemble b ι (lastVector b ι j c) = X j * c₀ c := by
  let f := ((assemble b ι).restrictScalars k).comp (lastVector b ι j)
  let g := (LinearMap.mulLeft k (X j)).comp (c₀).toLinearMap
  have he : f = g := by
    apply b.ext
    intro l
    change assemble b ι (lastVector b ι j (b l)) = X j * c₀ (b l)
    rw [lastVector, Basis.constr_basis, assemble, Finsupp.linearCombination_single, one_smul]
  exact DFunLike.congr_fun he c

/-- Last-letter expansion with all coefficient orderings explicit. -/
theorem reconstruction (x : T) (c : A) :
    assemble b ι (delta b ι x c) + c₀ (aug k A ι x * c) = x * c₀ c := by
  induction x using LetterRing.induction generalizing c with
  | const a => rw [delta_coeff, map_zero, zero_add, aug_coeff, map_mul]
  | var j => rw [delta_letter, assemble_last, aug_letter, zero_mul, map_zero, add_zero]
  | add x y hx hy =>
    rw [delta_add, map_add, map_add, add_mul, map_add, add_add_add_comm, hx, hy, add_mul]
  | mul x y hx hy =>
    rw [delta_mul, map_add, map_smul, smul_eq_mul, map_mul (aug k A ι), mul_assoc (aug k A ι x),
      add_assoc, hx, ← mul_add, hy, mul_assoc]

theorem constant_of_delta_zero {x : T} (h : delta b ι x 1 = 0) : x = c₀ (aug k A ι x) := by
  have he := reconstruction b ι x 1
  rwa [h, map_zero, zero_add, mul_one, map_one, mul_one, eq_comm] at he

/-- Individual additive coefficient operators. -/
def cut (c : A) (a : ι × β) : T →+ T :=
  AddMonoidHom.mk' (fun x => delta b ι x c a) fun x y => by rw [delta_add, add_apply]

theorem cut_mul (c : A) (a : ι × β) (x y : T) :
    cut b ι c a (x * y) = x * cut b ι c a y + cut b ι (aug k A ι y * c) a x := by
  change delta b ι (x * y) c a = _
  rw [delta_mul, add_apply, smul_apply]
  rfl

end
end FreeCenter.LetterRing
