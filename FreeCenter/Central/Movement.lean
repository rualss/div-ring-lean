module

public import FreeCenter.Limit.Segments

/-! Movement of endpoints and outerness, even on the centralizer
of a finite set. This is the support obstruction in `prop:dc`. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w} {S : Start.{u,v,w} k ι} {I : IntervalChain S}

namespace Limits

variable (L : Limits I)

def band (i : ℤ) (n : ℕ) : Subfield L.E := (L.interval i n).toRingHom.fieldRange

theorem band_right (i n) : L.band i n ≤ L.band i (n+1) := by
  rintro _ ⟨x,rfl⟩
  exact RingHom.mem_fieldRange.mpr ⟨_,L.left_face i n x⟩

theorem band_left (i n) : L.band (i+1) n ≤ L.band i (n+1) := by
  rintro _ ⟨x,rfl⟩
  exact RingHom.mem_fieldRange.mpr ⟨_,L.right_face i n x⟩

theorem band_mono {i j : ℤ} {n m : ℕ} (h : j ≤ i) (h' : i+n ≤ j+m) :
    L.band i n ≤ L.band j m := by
  have he (j : ℤ) (r : ℕ) : L.band (j+r) n ≤ L.band j (n+r) := by
    induction r generalizing j with
    | zero => simp
    | succ r ih =>
      rw [show j+↑(r+1) = j+1+r by omega]
      exact (ih (j+1)).trans (L.band_left _ _)
  have hs : Monotone (L.band j) := monotone_nat_of_le_succ (L.band_right _)
  have hm := he j (i-j).toNat
  rw [show j+↑(i-j).toNat = i by omega] at hm
  exact hm.trans (hs (by omega))

theorem band_pt {i j : ℤ} {n : ℕ} (h : i ≤ j) (h' : j ≤ i+n) (x : S.P.E) :
    L.pt j x ∈ L.band i n :=
  RingHom.mem_fieldRange.mpr ⟨(I.W n).pt (j-i).toNat x,
    (L.interval_pt _ _ _ (by omega) _).trans (by rw [show i+↑(j-i).toNat = j by omega])⟩

theorem scalar_band (i n) (x : k) : algebraMap k L.E x ∈ L.band i n :=
  RingHom.mem_fieldRange.mpr ⟨_,(L.interval i n).commutes x⟩

theorem finite_band {X : Set L.E} (hx : X.Finite) :
    ∃ n : ℕ, X ⊆ L.band (-(n : ℤ)) (2*n) := by
  obtain ⟨n,hn⟩ := L.even.finite_even hx
  refine ⟨n,fun x he => ?_⟩
  obtain ⟨a,ha⟩ := hn he
  exact RingHom.mem_fieldRange.mpr ⟨a,(L.centered_even n a).trans ha⟩

variable [Nonempty ι]

theorem outside_left {i j : ℤ} {n : ℕ} (hj : j < i) :
    ∃ x : S.P.E, L.pt j x ∉ L.band i n := by
  obtain ⟨x,_,hf⟩ := L.word_reserve j (n+(i-j).toNat)
  let a := Classical.arbitrary ι
  refine ⟨x a,fun he => ?_⟩
  have hh : L.pt j (x a) ∈ L.band (j+1) (n+(i-j).toNat) :=
    L.band_mono (by omega) (by omega) he
  obtain ⟨b,hb⟩ := RingHom.mem_fieldRange.mp hh
  exact hf.not_coeff a b hb.symm

omit [Nonempty ι] in
/-- The double centralizer in E constrains each extra image. -/
theorem pointwise {X : Set L.E} (hx : X.Finite) (f : L.E ≃+* L.E)
    (hf : ∀ a ∈ centralizer X, f a = a) (w : L.E) :
    f w ∈ generated k (insert w X) := by
  rw [← L.limit₀.1.double_centralizer _ (hx.insert w)]
  apply mem_centralizer.mpr
  intro a ha
  have he := hf _ (centralizer_anti (Set.subset_insert w X) ha)
  have h := congrArg f (mem_centralizer.mp ha w (Set.mem_insert _ _)).symm
  rwa [map_mul,map_mul,he] at h

omit [Nonempty ι] in
theorem preserves_band {X : Set L.E} (hx : X.Finite) (κ : L.E ≃ₐ[k] L.E)
    (γ : L.Eˣ) (hf : ∀ a ∈ centralizer X, ad γ (κ a) = a)
    {i n} (hs : X ⊆ L.band i n) (hg : (γ : L.E) ∈ L.band i n)
    (w : L.E) (hw : w ∈ L.band i n) : κ w ∈ L.band i n := by
  have he : ad γ (κ w) ∈ L.band i n :=
    (generated_le _).mpr ⟨L.scalar_band _ _,Set.insert_subset hw hs⟩
      (L.pointwise hx (κ.toRingEquiv.trans (ad γ)) hf w)
  have hh := mul_mem (mul_mem (inv_mem hg) he) hg
  rwa [ad_apply',← mul_assoc,← mul_assoc,inv_mul_cancel₀ γ.ne_zero,one_mul,
    inv_mul_cancel_right₀ γ.ne_zero] at hh

theorem no_negative {X : Set L.E} (hx : X.Finite) {i : ℤ} (hi : i < 0)
    (γ : L.Eˣ) (hf : ∀ a ∈ centralizer X, ad γ ((L.σ^i) a) = a) : False := by
  obtain ⟨n,hn⟩ := L.finite_band (hx.insert (γ : L.E))
  obtain ⟨w,hw⟩ := L.outside_left (n := 2*n) (j := i + -(n : ℤ)) (i := -n) (by omega)
  apply hw
  rw [← L.shift_pt]
  exact L.preserves_band hx _ _ hf ((Set.subset_insert _ _).trans hn) (hn (Set.mem_insert _ _))
    _ (L.band_pt le_rfl (by omega) _)

theorem no_translation {X : Set L.E} (hx : X.Finite) (i : ℤ) (γ : L.Eˣ)
    (hf : ∀ a ∈ centralizer X, ad γ ((L.σ^i) a) = a) : i = 0 := by
  rcases lt_trichotomy i 0 with hi | hi | hi
  · exact False.elim (L.no_negative hx hi γ hf)
  · exact hi
  · apply False.elim
    apply L.no_negative hx (neg_neg_of_pos hi) (umap (L.σ^(-i)).toAlgHom γ⁻¹)
    intro a ha
    have hh : ad γ⁻¹ a = (L.σ^i) a := by
      apply (ad γ).injective
      rw [← ad_mul,mul_inv_cancel,ad_one,hf a ha]
    refine (ad_map (L.σ^(-i)).toAlgHom γ⁻¹ a).symm.trans ?_
    rw [hh,AlgEquiv.coe_toAlgHom,← shift_add,neg_add_cancel,zpow_zero,
      AlgEquiv.one_apply]

theorem no_reflection {X : Set L.E} (hx : X.Finite) (i : ℤ) (γ : L.Eˣ)
    (hf : ∀ a ∈ centralizer X, ad γ ((L.σ^i) (L.τ a)) = a) : False := by
  obtain ⟨n,hn⟩ := L.finite_band (hx.insert (γ : L.E))
  let m := 2*n+i.natAbs+1
  let j := -(n : ℤ)+m
  have ht : insert (γ : L.E) X ⊆ L.band (-n) m :=
    hn.trans (L.band_mono le_rfl (by unfold m; omega))
  obtain ⟨a,ha⟩ := L.outside_left (n := m) (j := i + -j) (i := -n) (by unfold j m; omega)
  have hh := L.preserves_band hx (L.τ.trans (L.σ^i)) _ hf ((Set.subset_insert _ _).trans ht)
    (ht (Set.mem_insert _ _)) _ (L.band_pt (j := j) (by unfold j; omega) le_rfl
      (S.P.θ.symm a))
  apply ha
  change (L.σ ^ i) (L.τ (L.pt j (S.P.θ.symm a))) ∈ _ at hh
  rwa [L.tau_pt,AlgEquiv.apply_symm_apply,L.shift_pt] at hh

end Limits
end
end FreeCenter
