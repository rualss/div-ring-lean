module

public import FreeCenter.Degrees
public import Mathlib.RingTheory.NonUnitalSubring.Basic
public import Mathlib.Algebra.Field.Defs

/-! The final deduction of `thm:gen` from the preceding §5 results. -/

@[expose] public section

namespace FreeCenter

section Group

variable {G : Type*} [Group G] {x y z : G} {N : Subgroup G}

/-- Transport the exact positive relation of `lem:word`. -/
theorem WordRelation.map (h : WordRelation y z) {H : Type*} [Group H] (f : G →* H) :
    WordRelation (f y) (f z) := by
  simpa only [WordRelation, map_mul, map_one, map_pow] using congrArg f (show _ = 1 from h)

/-- The positive generation equality in `prop:posgen` survives simultaneous
conjugation of the pair. -/
theorem WordRelation.conj_generates [N.Normal] (h : WordRelation y z)
    (hg : Subsemigroup.closure ({y, z} : Set G) = N.toSubmonoid.toSubsemigroup) (d : G) :
    Subsemigroup.closure ({MulAut.conj d y, MulAut.conj d z} : Set G) =
      N.toSubmonoid.toSubsemigroup := by
  have he : Subgroup.closure ({y, z} : Set G) = N :=
    Subgroup.toSubmonoid_injective (Submonoid.toSubsemigroup_injective (h.closures.1.symm.trans hg))
  have hm := Subgroup.Normal.map_conj_eq N d
  nth_rw 1 [← he] at hm
  rw [MonoidHom.map_closure, MonoidHom.coe_ofClass, Set.image_pair] at hm
  have hd : WordRelation (MulAut.conj d y) (MulAut.conj d z) := h.map (MulAut.conj d).toMonoidHom
  rw [hd.closures.1, hm]

/-- Conjugacy in a normal subgroup, used with N in §5. -/
theorem conjugate_in_conj [N.Normal] (h : ∃ n ∈ N, MulAut.conj n y = z) (d : G) :
    ∃ n ∈ N, MulAut.conj n (MulAut.conj d y) = MulAut.conj d z := by
  obtain ⟨n, hn, rfl⟩ := h
  refine ⟨MulAut.conj d n, Subgroup.Normal.conj_mem n hn d, ?_⟩
  rw [MulAut.conj_apply _ (MulAut.conj d y), MulAut.conj_apply n y, map_mul, map_mul, map_inv]

end Group

variable {D : Type*} [DivisionRing D] {Y Z : Dˣ} {N : Subgroup Dˣ}

/-- Nonempty products suffice for the nonunital ring generation in `thm:gen`. -/
theorem ring_of_positive_generation
    (hg : Subsemigroup.closure ({Y, Z} : Set Dˣ) = N.toSubmonoid.toSubsemigroup)
    (hr : NonUnitalSubring.closure (Units.val '' (N : Set Dˣ)) = ⊤) :
    NonUnitalSubring.closure ({(Y : D), (Z : D)} : Set D) = ⊤ := by
  apply top_unique
  rw [← hr, NonUnitalSubring.closure_le]
  rintro _ ⟨x, hx, rfl⟩
  have hw : x ∈ Subsemigroup.closure ({Y, Z} : Set Dˣ) := by rw [hg]; exact hx
  clear hx
  induction hw using Subsemigroup.closure_induction with
  | mem x hx =>
    apply NonUnitalSubring.subset_closure
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · simp
    · obtain rfl := Set.mem_singleton_iff.mp hx
      simp
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- All conclusions of `thm:gen` from the precise intermediate facts of §5.
The choice of prescribed product z only needs conjugacy to Y in Dˣ. The
degree equivalence quantifies separately over positive generating pairs. -/
theorem generation_of_posgen (χ : Dˣ →* Multiplicative ℤ) (surj : Function.Surjective χ)
    (hk : χ.ker = N) {x z : Dˣ} (dx : degree χ x = 1) (hZ : Z = MulAut.conj x Y)
    (hw : WordRelation Y Z)
    (hg : Subsemigroup.closure ({Y, Z} : Set Dˣ) = N.toSubmonoid.toSubsemigroup)
    (hc : ∃ n ∈ N, MulAut.conj n Y = Z)
    (hr : NonUnitalSubring.closure (Units.val '' (N : Set Dˣ)) = ⊤)
    (hz : ∃ d : Dˣ, MulAut.conj d Y = z) :
    (∃ a b : Dˣ, Subsemigroup.closure ({a, b} : Set Dˣ) = ⊤ ∧ a * b = z ∧
      Subsemigroup.closure ({a * b, b * a} : Set Dˣ) = N.toSubmonoid.toSubsemigroup ∧
      (∃ n ∈ N, MulAut.conj n (a * b) = b * a) ∧
      NonUnitalSubring.closure ({↑(a * b), ↑(b * a)} : Set D) = ⊤ ∧
      WordRelation (a * b) (b * a)) ∧
    ∀ m n : ℤ, RealizesDegrees χ m n ↔
      m.natAbs.Coprime n.natAbs ∧ (m < 0 ∧ 0 < n ∨ n < 0 ∧ 0 < m) := by
  subst N
  obtain ⟨d, rfl⟩ := hz
  have hgd := hw.conj_generates hg d
  have dxd : degree χ (MulAut.conj d x) = 1 := by
    rw [MulAut.conj_apply, degree_mul, degree_mul, degree_inv, dx]; omega
  have hZd : MulAut.conj d Z = MulAut.conj (MulAut.conj d x) (MulAut.conj d Y) := by
    rw [hZ, MulAut.conj_apply x, map_mul, map_mul, map_inv]
    rfl
  obtain ⟨a, b, hab, h₁, h₂, da, db⟩ := positive_pair_of_kernel dxd hZd hgd
  refine ⟨⟨a, b, hab, h₁, ?_⟩, fun _ _ => realizesDegrees_iff ⟨a, b, hab, da, db⟩ surj⟩
  rw [h₁, h₂]
  exact ⟨hgd, conjugate_in_conj hc d, ring_of_positive_generation hgd hr,
    hw.map (MulAut.conj d).toMonoidHom⟩

end FreeCenter
