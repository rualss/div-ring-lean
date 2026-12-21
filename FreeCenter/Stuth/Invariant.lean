module

public import FreeCenter.Stuth.Action

/-! A normalized proper division subring is centralized, assuming
division generation at the current depth. For a unit x outside K,
intersect K with its conjugate by 1+x and use the center of the
intersection. See `base:stuth`. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Stuth

variable {D : Type*} [DivisionRing D] {K : Subfield D} {H : Subgroup Dˣ}
    {x y z g : Dˣ}


variable {n : ℕ}

theorem commutative (hs : GeneratesAt D n) (hl : Level n H) (h : H ≤ normalizer K)
    (hn : ¬ H ≤ Subgroup.center Dˣ) (hk : K ≤ centralizer K) : K ≤ ringCenter D := by
  intro t ht
  apply central_of_generates (hs _ hl hn)
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := inner_action hs hl h hx
  have he := mem_centralizer.mp (hk ha) _ ht
  have hf := mem_centralizer.mp hb _ ht
  rw [Units.val_mul,mul_assoc,← hf,← mul_assoc,← he,mul_assoc]

theorem center_fixed (hs : GeneratesAt D n) (hl : Level n H) (h : H ≤ normalizer K)
    (hn : ¬ H ≤ Subgroup.center Dˣ) : centralizerIn K K ≤ ringCenter D := by
  have he : H ≤ normalizer (centralizerIn K K) := by
    apply norm_iff.mpr
    intro g hg t ht
    exact ⟨acts (h hg) ht.1,acts (normal_centralizer h hg) ht.2⟩
  apply commutative hs hl he hn
  intro x hx
  exact mem_centralizer.mpr fun t ht => mem_centralizer.mp hx.2 _ ht.1

theorem overlap (hx : x ∈ normalizer K) (hn : (x : D) ∉ K) {u : Dˣ}
    (hu : (u : D) = 1+x) :
    centralizerIn K {(x : D)} = K ⊓ K.comap (ad u).toRingHom := by
  have he : (u : D) = (x : D)+1 := hu.trans (add_comm _ _)
  apply le_antisymm
  · intro a ha
    have hc : (u : D)*a = a*u := by
      rw [he,add_mul,mul_add,mem_centralizer.mp ha.2 _ rfl,one_mul,mul_one]
    exact ⟨ha.1,show ad u a ∈ K from by rw [(ad_eq_iff ..).mpr hc]; exact ha.1⟩
  intro a ha
  have hm := acts hx ha.1
  have hw : ad u a ∈ K := ha.2
  rw [ad_apply'] at hm
  rw [ad_apply',he] at hw
  exact ⟨ha.1,mem_centralizer.mpr (by rintro _ rfl; exact cartan_commute_of_notMem hn ha.1 hm hw)⟩

theorem overlap_invariant (h : H ≤ normalizer K) (hx : x ∈ H) (hn : (x : D) ∉ K)
    {u : Dˣ} (hu : (u : D) = 1+x) :
    joinAt H u ≤ normalizer (centralizerIn K {(x : D)}) := by
  rw [overlap (h hx) hn hu]
  apply norm_iff.mpr
  intro g hg a ha
  refine ⟨acts (h hg.1) ha.1,?_⟩
  change ad u (ad g a) ∈ K
  rw [← ad_mul,show u*g = MulAut.conj u g * u by rw [MulAut.conj_apply,inv_mul_cancel_right],ad_mul]
  exact acts (h (show MulAut.conj u g ∈ H from hg.2)) ha.2

theorem outside_commutes (hs : GeneratesAt D n) (hl : Level n H) (h : H ≤ normalizer K)
    (hx : x ∈ H) (hn : (x : D) ∉ K) : x ∈ unitsOf (centralizer K) := by
  by_cases hz : x ∈ Subgroup.center Dˣ
  · rw [← unitsOf_ringCenter] at hz
    exact unitsOf_mono (centralizer_anti (Set.subset_univ _)) hz
  have h₀ : 1 + (x : D) ≠ 0 := fun he => hn
    (by rw [eq_neg_of_add_eq_zero_right he]; exact neg_mem (one_mem _))
  let u := Units.mk0 _ h₀
  have hxu : x ∈ joinAt H u := mem_join hx (one_plus_commutes rfl (.refl x))
  have hc := center_fixed hs (hl.join u) (overlap_invariant h hx hn rfl)
    (fun he => hz (he hxu))
  obtain ⟨a,ha,b,hb,hab⟩ := inner_action hs hl h hx
  have he : Commute x a := by
    rw [← hab]
    exact (Commute.refl _).mul_left (central_commute ha hb).symm
  have ha' : (a : D) ∈ centralizerIn K {(x : D)} :=
    ⟨ha,mem_centralizer.mpr (by rintro _ rfl; exact congrArg Units.val he.eq)⟩
  have hh : (a : D) ∈ ringCenter D := by
    apply hc
    refine ⟨ha',mem_centralizer.mpr ?_⟩
    intro y hy
    have hxy := mem_centralizer.mp hy.2 (x : D) rfl
    have hby := mem_centralizer.mp hb _ hy.1
    rw [← hab,Units.val_mul,mul_assoc,← hby,← mul_assoc,← mul_assoc,mul_left_inj' b.ne_zero] at hxy
    exact hxy.symm
  rw [← hab]
  exact mul_mem (unitsOf_mono (centralizer_anti (Set.subset_univ _))
    (show a ∈ unitsOf (ringCenter D) from hh)) hb

end Stuth
end
end FreeCenter
