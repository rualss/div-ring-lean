module

public import FreeCenter.Intermediate.Monomials
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! Rotations and reflections and the classification of maximal and
small subgroups for `thm:fields`(a,b). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Dih

open DihedralGroup


def rot (i : ℤ) : Dih := r i
def flip (i : ℤ) : Dih := sr (-i)

theorem cases (g : Dih) : (∃ i, g = rot i) ∨ ∃ i, g = flip i := by
  rcases g with i | i
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨-(show ℤ from i),by rw [flip,neg_neg]⟩

@[simp] theorem rot_zero : rot 0 = 1 := r_zero
@[simp] theorem rot_mul (a b) : rot a * rot b = rot (a+b) := rfl
@[simp] theorem rot_flip (a b) : rot a * flip b = flip (a+b) := by
  change sr ((-b)-a : ℤ) = sr (-(a+b))
  rw [neg_add, sub_eq_add_neg,add_comm]; rfl
@[simp] theorem flip_rot (a b) : flip a * rot b = flip (a-b) := by
  change sr ((-a)+b : ℤ) = sr (-(a-b))
  rw [neg_sub,sub_eq_add_neg,add_comm]; rfl
@[simp] theorem flip_mul (a b) : flip a * flip b = rot (a-b) := by
  change rot (-b- -a) = _
  rw [neg_sub_neg]
@[simp] theorem rot_inv (a) : (rot a)⁻¹ = rot (-a) := rfl
@[simp] theorem flip_inv (a) : (flip a)⁻¹ = flip a := rfl
@[simp] theorem flip_ne_rot (a b) : flip a ≠ rot b := by simp [flip,rot]
@[simp] theorem rot_ne_flip (a b) : rot a ≠ flip b := (flip_ne_rot _ _).symm
@[simp] theorem rot_inj {a b} : rot a = rot b ↔ a=b := ⟨fun h => r.inj h,congrArg rot⟩
@[simp] theorem flip_inj {a b} : flip a = flip b ↔ a=b := by
  apply Iff.intro
  · exact fun h => neg_injective (sr.inj h)
  · exact congrArg flip

def steps (H : Subgroup Dih) : AddSubgroup ℤ where
  carrier := {a | rot a ∈ H}
  zero_mem' := by change rot 0 ∈ H; rw [rot_zero]; exact H.one_mem
  neg_mem' := fun hx => H.inv_mem hx
  add_mem' := fun hx hy => H.mul_mem hx hy

def rotations : Subgroup Dih where
  carrier := Set.range rot
  one_mem' := ⟨_,rot_zero⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_,(rot_mul ..).symm⟩
  inv_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨_,(rot_inv ..).symm⟩

theorem rot_mem (i) : rot i ∈ rotations := ⟨i,rfl⟩
theorem no_flip (j) : flip j ∉ rotations := by rintro ⟨a,h⟩; exact rot_ne_flip _ _ h

theorem rotations_ne_top : rotations ≠ ⊤ := fun he => no_flip 0 (he.symm ▸ Subgroup.mem_top _)

theorem has_flip {H : Subgroup Dih} (h : ¬ H ≤ rotations) : ∃ j, flip j ∈ H := by
  contrapose! h
  intro x hx
  rcases cases x with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact rot_mem _
  · exact (h _ hx).elim

/-- Adding a reflection to an arbitrary rotation subgroup. -/
def reflected (S : AddSubgroup ℤ) (j : ℤ) : Subgroup Dih where
  carrier := {g | (∃ a ∈ S, g = rot a) ∨ ∃ a ∈ S, g = flip (a+j)}
  one_mem' := Or.inl ⟨0,zero_mem _,rot_zero.symm⟩
  inv_mem' := by
    rintro _ (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)
    · exact Or.inl ⟨-a,neg_mem ha,rfl⟩
    · exact Or.inr ⟨a,ha,rfl⟩
  mul_mem' := by
    rintro _ _ (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩) (⟨b,hb,rfl⟩|⟨b,hb,rfl⟩)
    · exact Or.inl ⟨_,add_mem ha hb,rfl⟩
    · exact Or.inr ⟨_,add_mem ha hb,by rw [rot_flip,add_assoc]⟩
    · exact Or.inr ⟨_,sub_mem ha hb,by rw [flip_rot,add_sub_right_comm]⟩
    · exact Or.inl ⟨_,sub_mem ha hb,by rw [flip_mul,add_sub_add_right_eq_sub]⟩

variable {S : AddSubgroup ℤ} {H : Subgroup Dih} {i j : ℤ}

@[simp] theorem rot_reflected : rot i ∈ reflected S j ↔ i ∈ S := by
  change ((∃ a ∈ S, rot i = rot a) ∨ ∃ a ∈ S, rot i = flip (a+j)) ↔ _
  simp

@[simp] theorem flip_reflected : flip i ∈ reflected S j ↔ i-j ∈ S := by
  change ((∃ a ∈ S, flip i = rot a) ∨ ∃ a ∈ S, flip i = flip (a+j)) ↔ _
  simp only [flip_ne_rot,and_false,exists_false,false_or,flip_inj,← sub_eq_iff_eq_add]
  simp

theorem flip_self (S : AddSubgroup ℤ) (j : ℤ) : flip j ∈ reflected S j :=
  flip_reflected.mpr (by simp)

theorem reflected_le : reflected S j ≤ H ↔ S ≤ steps H ∧ flip j ∈ H := by
  constructor
  · exact fun h => ⟨fun _ hi => h (rot_reflected.mpr hi),h (flip_self ..)⟩
  · rintro ⟨h,hj⟩ _ (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)
    · exact h ha
    · rw [← rot_flip]; exact mul_mem (show rot a ∈ H from h ha) hj

theorem reflected_steps (h : flip j ∈ H) : reflected (steps H) j = H := by
  refine le_antisymm (reflected_le.mpr ⟨le_rfl,h⟩) ?_
  intro g hg
  rcases cases g with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · exact rot_reflected.mpr hg
  · exact flip_reflected.mpr (show rot (a-j) ∈ H from (flip_mul a j) ▸ H.mul_mem hg h)

theorem steps_reflected (S : AddSubgroup ℤ) (j : ℤ) : steps (reflected S j) = S :=
  SetLike.ext (fun _ => rot_reflected)

theorem reflected_top (j) : reflected ⊤ j = ⊤ := by
  apply top_unique
  intro g _
  rcases cases g with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> simp

theorem reflections_eq (h : i-j ∈ S) : reflected S i = reflected S j := by
  rw [← reflected_steps (H := reflected S j) (j := i) (flip_reflected.mpr h),steps_reflected]

theorem rotations_max : IsCoatom rotations := by
  refine ⟨rotations_ne_top,fun H h => ?_⟩
  obtain ⟨i,hi⟩ := has_flip (not_le_of_gt h)
  apply top_unique
  rw [← reflected_top i,reflected_le]
  exact ⟨fun a _ => h.le (rot_mem a),hi⟩


theorem steps_cyclic (S : AddSubgroup ℤ) :
    ∃ n : ℕ, S = AddSubgroup.zmultiples (n : ℤ) := by
  obtain ⟨a,ha⟩ := IsAddCyclic.exists_generator (α := S)
  refine ⟨a.val.natAbs,?_⟩
  rw [Int.zmultiples_natAbs]
  refine le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr a.prop)
  intro x hx
  obtain ⟨n,hn⟩ := ha ⟨x,hx⟩
  exact ⟨n,congrArg Subtype.val hn⟩

def step (p : ℕ) := AddSubgroup.zmultiples (p : ℤ)

theorem step_le {m n} : step m ≤ step n ↔ n ∣ m := by
  rw [step,step,Int.zmultiples_le_zmultiples_iff,Int.natCast_dvd_natCast]

theorem step_one : step 1 = ⊤ := by
  apply top_unique
  intro x _
  rw [step,Int.mem_zmultiples_iff,Nat.cast_one]
  exact one_dvd _

theorem step_eq_top {m} : step m = ⊤ ↔ m = 1 := by
  rw [← step_one,le_antisymm_iff,step_le,step_le]
  exact ⟨fun h => Nat.dvd_antisymm h.2 h.1,by rintro rfl; simp⟩

theorem reflected_max {p : ℕ} (hp : p.Prime) (j : ℤ) : IsCoatom (reflected (step p) j) := by
  constructor
  · intro he
    apply hp.ne_one
    apply step_eq_top.mp
    rw [← steps_reflected (step p) j,he]
    exact top_unique fun a _ => Subgroup.mem_top (rot a)
  · intro H hh
    obtain ⟨h,hj⟩ := reflected_le.mp hh.le
    obtain ⟨d,hd⟩ := steps_cyclic (steps H)
    change steps H = step d at hd
    rw [hd] at h
    rcases (Nat.dvd_prime hp).mp (step_le.mp h) with h' | h'
    · rw [← reflected_steps hj,hd,h',step_one,reflected_top]
    · exfalso
      apply hh.ne
      rw [← reflected_steps hj,hd,h']

theorem coatom_iff : IsCoatom H ↔ H = rotations ∨
    ∃ p : ℕ, p.Prime ∧ ∃ j : ℤ, 0 ≤ j ∧ j < p ∧ H = reflected (step p) j := by
  constructor
  · intro h
    by_cases hr : H ≤ rotations
    · exact Or.inl (hr.eq_or_lt.resolve_right fun he => rotations_ne_top (h.2 _ he))
    obtain ⟨j,hj⟩ := has_flip hr
    obtain ⟨n,hn⟩ := steps_cyclic (steps H)
    change steps H = step n at hn
    have hh : H = reflected (step n) j := by rw [← hn,reflected_steps hj]
    have hn' : n ≠ 1 := fun e => h.1 (hh.trans (by rw [e,step_one,reflected_top]))
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hn'
    have h₀ : H ≤ reflected (step p) j := by
      conv_lhs => rw [hh]
      rw [reflected_le,steps_reflected]
      exact ⟨step_le.mpr hpn,flip_self ..⟩
    have hh' := h₀.eq_or_lt.resolve_right fun he => (reflected_max hp j).1 (h.2 _ he)
    have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    exact Or.inr ⟨p,hp,j%p,Int.emod_nonneg _ hpos.ne',Int.emod_lt_of_pos _ hpos,
      hh'.trans (reflections_eq (Int.mem_zmultiples_iff.mpr Int.dvd_self_sub_emod))⟩
  · rintro (rfl | ⟨p,hp,j,_,_,rfl⟩)
    · exact rotations_max
    · exact reflected_max hp _

theorem no_steps (h : steps H = ⊥) (hn : H ≠ ⊥) : ∃ j, H = reflected ⊥ j := by
  have he : ¬ H ≤ rotations := by
    intro he
    apply hn
    apply bot_unique
    intro g hg
    obtain ⟨i,rfl⟩ := he hg
    have hi : i ∈ steps H := hg
    rw [h,AddSubgroup.mem_bot] at hi
    rw [hi,rot_zero]
    exact one_mem _
  obtain ⟨j,hj⟩ := has_flip he
  exact ⟨j,by rw [← h,reflected_steps hj]⟩

theorem plain_reflection (i : ℤ) : (reflected ⊥ i : Set Dih) = {1,flip i} := by
  ext g
  rcases cases g with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · simp only [SetLike.mem_coe,rot_reflected,AddSubgroup.mem_bot,Set.mem_insert_iff,
      Set.mem_singleton_iff,rot_ne_flip,or_false,← rot_zero,rot_inj]
  · simp only [SetLike.mem_coe,flip_reflected,AddSubgroup.mem_bot,Set.mem_insert_iff,
      Set.mem_singleton_iff,← rot_zero,flip_ne_rot,false_or,flip_inj,sub_eq_zero]

end Dih
end
end FreeCenter
