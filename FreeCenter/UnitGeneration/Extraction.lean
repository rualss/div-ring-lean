module

public import FreeCenter.UnitGeneration.Word

/-! Extracting a and t, then E units, with the same v at every
stage, `prop:posgen`, lines 977–988. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section


theorem conj_mem_of_mem {G : Type*} [Group G] {H : Subgroup G} {x y : G}
    (hx : x ∈ H) (hy : y ∈ H) : MulAut.conj x y ∈ H :=
  mul_mem (mul_mem hx hy) (inv_mem hx)

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I) (j : ι) {H : Subgroup L.twins.Dˣ}

def seed : S.P.Eˣ →* L.twins.Dˣ := L.twins.inU.comp (umap L.atZero.e)

theorem seed_mem (hs : L.twins.sD ∈ H) (hu : L.twins.inU (L.parameters j) ∈ H)
    (hb : L.twins.inU (L.beta j) ∈ H) {x : S.P.Eˣ} (hx : x ∈ S.words j) :
    L.seed x ∈ H := by
  suffices hh : S.words j ≤ H.comap L.seed from hh hx
  apply (Subgroup.closure_le _).mpr
  rintro _ (rfl | rfl | h)
  · exact hu
  · exact hb
  · obtain rfl := Set.mem_singleton_iff.mp h
    change L.twins.inU (umap L.atZero.e S.P.c) ∈ H
    rw [L.atZero.square]
    change L.twins.cD ∈ H
    rw [← L.twins.sD_square]; exact H.pow_mem hs 2

theorem seed_shift (m : ℤ) (x : S.P.Eˣ) :
    L.twins.inU (umap (L.pt m) x) = MulAut.conj (L.twins.tD ^ m) (L.seed x) :=
  Units.ext (L.twins.ad_pow m (L.atZero.e x)).symm

theorem seed_reflect (x) : L.seed (S.P.reflect x) = MulAut.conj L.twins.sD (L.seed x) := by
  rw [seed,MonoidHom.comp_apply,L.atZero.reflect]
  exact (L.twins.inU_reflect _).symm

/-- Step 2. Only the four units t,s,U,β need be present. -/
theorem core (ht : L.twins.tD ∈ H) (hs : L.twins.sD ∈ H) (hu : L.twins.inU (L.parameters j) ∈ H)
    (hb : L.twins.inU (L.beta j) ∈ H) (e : L.Eˣ) : L.twins.inU e ∈ H := by
  let p := fun l : Fin (1+1) => if l = 0 then -(e : L.E) else 1
  obtain ⟨g,hg,a,b,l,hl,r,hr,he⟩ := L.solve_word j 1 (by decide) p 0 (by simp [p])
  have hh : L.twins.inU g ∈ H := by
    rw [he,map_mul,L.seed_shift,L.seed_shift,L.seed_reflect]
    exact mul_mem (conj_mem_of_mem (zpow_mem ht a) (L.seed_mem j hs hu hb hl))
      (conj_mem_of_mem (zpow_mem ht b) (conj_mem_of_mem hs (L.seed_mem j hs hu hb hr)))
  rw [Fin.sum_univ_succ,Fin.sum_univ_one] at hg
  have heq : L.σ g = (e : L.E)*g := by
    have := eq_neg_of_add_eq_zero_right hg
    simpa [p] using this
  have he' : umap L.σ.toAlgHom g = e*g := Units.ext heq
  have hh' := conj_mem_of_mem ht hh
  rw [L.twins.inU_conj,show umap L.twins.σ.toAlgHom g = e*g from he',map_mul] at hh'
  exact (H.mul_mem_cancel_right hh).mp hh'

theorem extract_D :
    MulAut.conj (L.twins.tD^2) (MulAut.conj L.twins.sD (L.seed (S.extra true j))) =
      L.twins.inU (L.a j) ^ (-2 : ℤ) * L.seed (S.extra false j) * L.twins.inU (L.a j) ^ 3 := by
  have hh := congrArg L.twins.inU (L.extraction j)
  rw [map_mul,map_mul,map_zpow,map_pow] at hh
  refine Eq.trans ?_ hh
  rw [← seed_reflect,seed,MonoidHom.comp_apply,L.atZero.reflect]
  apply Units.ext
  exact (show ad (L.twins.tD^2) (L.twins.inE (L.B₀.reflect (umap L.atZero.e (S.extra true j)))) = _
    from by
      have hh := L.twins.ad_pow 2 (L.B₀.reflect (umap L.atZero.e (S.extra true j)))
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,zpow_natCast] at hh
      exact hh)

namespace Root

variable {L} (F : L.Root) (j : ι)

theorem extract_pi :
    MulAut.conj (F.π j ^ 2) (MulAut.conj L.twins.sD (L.seed (S.extra true j))) =
      L.seed (S.extra false j) * L.twins.inU (L.a j) := by
  have hπ := (F.identities j).2.2.2.2.2.2
  have hc : Commute (L.twins.inU (L.a j)) L.twins.tD := (L.fixed_U (S.a j)).symm
  rw [hπ,hc.mul_pow,map_mul,MulAut.mul_apply,L.extract_D,MulAut.conj_apply]
  let a := L.twins.inU (L.a j)
  let l := L.seed (S.extra false j)
  change a^2 * (a ^ (-2 : ℤ)*l*a^3) * (a^2)⁻¹ = l*a
  rw [show a ^ (-2 : ℤ) = (a^2)⁻¹ from by rw [zpow_neg]; rfl,
    ← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,pow_succ' a 2,mul_assoc l,
    mul_inv_cancel_right]

theorem get_core (hy : F.Y ∈ H) (hz : F.squareZ j ∈ H) :
    L.twins.tD ∈ H ∧ L.twins.sD ∈ H ∧ L.twins.inU (L.parameters j) ∈ H ∧ L.twins.inU (L.beta j) ∈ H := by
  obtain ⟨_,_,_,_,_,hβ,hπ⟩ := F.identities j
  have hs : L.twins.sD ∈ H := F.square_Y ▸ H.pow_mem hy 2
  have hb : L.twins.inU (L.beta j) ∈ H := hβ ▸ H.pow_mem hz 2
  have hu : L.twins.inU (L.parameters j) ∈ H := F.inD j ▸ conj_mem_of_mem hy hb
  have he (b) := L.seed_mem j hs hu hb (S.extra_word b j)
  have hp : F.π j ∈ H := mul_mem hz (inv_mem hs)
  have hh := conj_mem_of_mem (H.pow_mem hp 2) (conj_mem_of_mem hs (he true))
  rw [F.extract_pi] at hh
  have ha := (H.mul_mem_cancel_left (he false)).mp hh
  rw [hπ] at hp
  exact ⟨(H.mul_mem_cancel_left ha).mp hp,hs,hu,hb⟩

end Root
end Limits
end
end FreeCenter
