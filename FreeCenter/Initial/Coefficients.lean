module

public import FreeCenter.Initial.Parameters

/-! Identification of the two presentations of K in `con:initial`
(line 571) and `lem:params` (line 620). -/

@[expose] public section

namespace FreeCenter.Initial

open SkewGroup FreeAction

noncomputable section

attribute [local instance] onRows onFirst onLetters onLetters_comm


section FirstFractions

variable (k C G α : Type*) [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α]

@[instance_reducible] def onR : MulAction G (Row α) where
  smul g p := (p.1,g • p.2)
  one_smul p := Prod.ext rfl (one_smul G p.2)
  mul_smul g h p := Prod.ext rfl (mul_smul g h p.2)

attribute [local instance] onR

abbrev RFrac := FieldOf (First k C α) G

omit [UniqueProds G] in
theorem equivariant (g : G) (x : First k C α) :
    rowsIncl k C α (g • x) = g • rowsIncl k C α x := by
  let i := (rowsIncl k C α).toRingHom
  let l := i.comp (MulSemiringAction.toRingHom G _ g)
  let r := (MulSemiringAction.toRingHom G _ g).comp i
  suffices h : l = r from DFunLike.congr_fun h x
  apply freeField_hom_ext
  · intro a
    change rowsIncl k C α (g • freeCoeff _ _ _ a) = g • rowsIncl k C α (freeCoeff _ _ _ a)
    rw [onLetters_coeff, rowsIncl_coeff, onLetters_coeff]
  · intro a
    change rowsIncl k C α (g • freeVar _ _ _ a) = g • rowsIncl k C α (freeVar _ _ _ a)
    rw [onLetters_var, rowsIncl_var, rowsIncl_var, onLetters_var]
    rfl

/-- Frac(Cᵣ ⋊ Λ) inside the ground division ring. -/
def firstFrac : RFrac k C G α →ₐ[k] Ground k C G α :=
  extend (rowsIncl k C α) (equivariant k C G α)

theorem firstFrac_base (x : First k C α) :
    firstFrac k C G α (coeffHom k (First k C α) G x) = groundMap k C G α (rowsIncl k C α x) :=
  extend_constants _ _ _

theorem firstFrac_shift (g : G) :
    firstFrac k C G α (shifts (inclusion (First k C α) G) g) = permUnits k C G α g :=
  extend_shifts _ _ _

end FirstFractions

theorem skew_range {k A D G : Type*} [Field k] [DivisionRing A] [DivisionRing D]
    [Algebra k A] [Algebra k D] [CommGroup G] [UniqueProds G] [MulSemiringAction G A]
    [SMulCommClass G k A] (i : FieldOf A G →ₐ[k] D) :
    i.toRingHom.fieldRange = Subfield.closure
      (Set.range (fun x => i (coeffHom k A G x)) ∪
       Set.range (fun g => i (shifts (inclusion A G) g))) := by
  have h := congrArg (Subfield.map i.toRingHom) (generate_of_skew _ (fractions A G).generate)
  rw [Subfield.map_top, RingHom.map_field_closure, Set.image_union, ← Set.range_comp,
    ← Set.range_comp] at h
  exact h.symm

variable {k C G α : Type*} [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α] (T : Tower (rho k C G α))


attribute [local instance] onR

def smaller := T.base.comp (firstFrac k C G α)
def firstMap := (bothMap T).comp (rowsIncl k C α)

theorem smaller_range : (smaller T).toRingHom.fieldRange =
    Subfield.closure (Set.range (firstMap T) ∪ Set.range (fun g => (perms T g : T.Ω))) := by
  rw [skew_range]
  simp only [smaller, AlgHom.comp_apply, firstFrac_base, firstFrac_shift]
  rfl

def K := (coeff T).toRingHom.fieldRange

theorem K_range : K T =
    Subfield.closure (Set.range (firstMap T) ∪ Set.range (fun g => (shiftsAll T g : T.Ω))) := by
  rw [K, skew_range]
  simp only [show coeffHom k (First k C α) (Moves G) = firstCoeff k C G α from rfl,
    show shifts (inclusion (First k C α) (Moves G)) = coeffShifts k C G α from rfl,
    coeff_first, coeff_shifts]
  rfl

theorem c_mem : (T.c : T.Ω) ∈ K T := RingHom.mem_fieldRange.mpr ⟨_, coeff_c T⟩

theorem smaller_le : (smaller T).toRingHom.fieldRange ≤ K T := by
  rw [smaller_range, K_range]
  apply Subfield.closure_mono
  apply Set.union_subset_union_right
  rintro _ ⟨g, rfl⟩
  exact ⟨(g,1), by
    change (↑(perms T g * T.c ^ (0 : ℤ)) : T.Ω) = _
    rw [zpow_zero, mul_one]⟩

/-- The combined fractions are generated over Frac(Cᵣ ⋊ Λ) by c. -/
theorem K_generates : K T =
    Subfield.closure (insert (T.c : T.Ω) (Set.range (smaller T))) := by
  refine le_antisymm ?_ (Subfield.closure_le.mpr (Set.insert_subset (c_mem T)
    (by rintro _ ⟨x, rfl⟩; exact smaller_le T (RingHom.mem_fieldRange.mpr ⟨_, rfl⟩))))
  let S := Subfield.closure (insert (T.c : T.Ω) (Set.range (smaller T)))
  have hs : (smaller T).toRingHom.fieldRange ≤ S := by
    intro x hx
    obtain ⟨a,rfl⟩ := RingHom.mem_fieldRange.mp hx
    exact Subfield.subset_closure (Or.inr ⟨a,rfl⟩)
  rw [smaller_range, Subfield.closure_le] at hs
  rw [K_range, Subfield.closure_le]
  rintro _ (h | ⟨g,rfl⟩)
  · exact hs (Or.inl h)
  change (↑(perms T g.1 * T.c ^ g.2.toAdd) : T.Ω) ∈ S
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val]
  exact mul_mem (hs (Or.inr ⟨_,rfl⟩)) (zpow_mem (Subfield.subset_closure (Set.mem_insert _ _)) _)

theorem c_independent : IndependentPowers (smaller T).toRingHom (T.c : T.Ω) :=
  (T.independent_c.restrict T.i.toRingHom).restrict (firstFrac k C G α).toRingHom

theorem K_even : K T ≤ T.H.even := by
  rw [K_generates, Subfield.closure_le]
  refine Set.insert_subset T.even_c ?_
  rintro _ ⟨x,rfl⟩
  exact T.even_base _


theorem ad_first :
    (ad T.s).toRingHom '' Set.range (firstMap T) = Set.range (firstMap T) := by
  let i := firstMap T
  have he : i.toRingHom.fieldRange = Subfield.closure
      (Set.range (fun x => bothMap T (freeCoeff k C (Rows α) x)) ∪
        Set.range (fun p => bothMap T (freeVar k C (Rows α) (.inl p)))) := by
    have h := congrArg (Subfield.map i.toRingHom) (show Subfield.closure _ = ⊤ from
      freeVar_generates k C (Row α))
    rw [Subfield.map_top, RingHom.map_field_closure, Set.image_union, ← Set.range_comp,
      ← Set.range_comp] at h
    simpa only [Function.comp_def, i, firstMap, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AlgHom.comp_apply, rowsIncl_coeff, rowsIncl_var] using h.symm
  have he' : (i.toRingHom.fieldRange.map (ad T.s).toRingHom) = i.toRingHom.fieldRange := by
    rw [he, RingHom.map_field_closure, Set.image_union]
    congr 2
    · rw [← Set.range_comp]
      simp only [Function.comp_def, RingEquiv.coe_toRingHom, Tower.s,
        pow_two, ad_mul, y_action, rho_coeff]
    · ext x
      constructor
      · rintro ⟨_,⟨p,rfl⟩,rfl⟩
        exact ⟨_, (theta_r T p).symm⟩
      · rintro ⟨⟨j,e⟩,rfl⟩
        exact ⟨_, ⟨(j-1,e),rfl⟩, (theta_r T (j-1,e)).trans (by simp)⟩
  exact congrArg (fun S : Subfield T.Ω => (S : Set T.Ω)) he'

theorem theta_perms (g : G) : ad T.s (perms T g) = perms T g :=
  (T.s_action (permUnits k C G α g)).trans (by rw [rho_perm, rho_perm]; rfl)

theorem ad_smaller :
    (ad T.s).toRingHom '' Set.range (smaller T) = Set.range (smaller T) := by
  have h : (smaller T).toRingHom.fieldRange.map (ad T.s).toRingHom =
      (smaller T).toRingHom.fieldRange := by
    rw [smaller_range, RingHom.map_field_closure, Set.image_union, ad_first, ← Set.range_comp]
    simp only [Function.comp_def, RingEquiv.coe_toRingHom, theta_perms]
  exact congrArg (fun S : Subfield T.Ω => (S : Set T.Ω)) h

theorem ad_K : (K T).map (ad T.s).toRingHom = K T := by
  have h : (ad T.s).toRingHom T.c = T.c :=
    (ad_eq_iff _ _ _).mpr (congrArg Units.val ((Commute.refl T.s).pow_right 2).eq)
  rw [K_generates, RingHom.map_field_closure, Set.image_insert_eq, ad_smaller, h]

theorem ad_c_smaller :
    (ad T.c).toRingHom '' Set.range (smaller T) = Set.range (smaller T) := by
  have h : ⇑(ad T.c).toRingHom = ⇑(ad T.s).toRingHom ∘ ⇑(ad T.s).toRingHom := by
    funext x
    exact (by rw [Tower.c, pow_two]; exact ad_mul ..)
  rw [h, Set.image_comp, ad_smaller, ad_smaller]

theorem skew_rule (x : RFrac k C G α) :
    ad T.c (smaller T x) = T.base ((rho k C G α ^ 4) (firstFrac k C G α x)) :=
  T.c_action _

/-- The two clauses identifying the skew coefficient automorphism
and the generated skew extension in line 571. -/
theorem K_skew :
    ∃ σ : RFrac k C G α ≃+* RFrac k C G α,
      (∀ x, firstFrac k C G α (σ x) = (rho k C G α ^ 4) (firstFrac k C G α x)) ∧
      (∀ x, ad T.c (smaller T x) = smaller T (σ x)) ∧
      IndependentPowers (smaller T).toRingHom (T.c : T.Ω) ∧
      K T = Subfield.closure (insert (T.c : T.Ω) (Set.range (smaller T))) := by
  have h (x) : ∃ y, smaller T y = ad T.c (smaller T x) := by
    have hm : ad T.c (smaller T x) ∈ (ad T.c).toRingHom '' Set.range (smaller T) :=
      ⟨_, ⟨x,rfl⟩, rfl⟩
    rwa [ad_c_smaller] at hm
  choose f hf using h
  have hi := (smaller T).toRingHom.injective
  let σ : RFrac k C G α →+* RFrac k C G α :=
    { toFun := f
      map_zero' := hi (by change smaller T (f 0) = smaller T 0; simp only [hf, map_zero])
      map_one' := hi (by change smaller T (f 1) = smaller T 1; simp only [hf, map_one])
      map_add' := fun x y => hi (by
        change smaller T (f (x+y)) = smaller T (f x + f y)
        simp only [hf, map_add])
      map_mul' := fun x y => hi (by
        change smaller T (f (x*y)) = smaller T (f x * f y)
        simp only [hf, map_mul]) }
  have hs : Function.Surjective σ := by
    intro x
    have hm : smaller T x ∈ Set.range (smaller T) := ⟨x,rfl⟩
    rw [← ad_c_smaller] at hm
    obtain ⟨_,⟨y,rfl⟩,he⟩ := hm
    exact ⟨y, hi ((hf y).trans he)⟩
  refine ⟨RingEquiv.ofBijective σ ⟨σ.injective,hs⟩, fun x => ?_,
    fun x => (hf x).symm, c_independent T, K_generates T⟩
  exact T.base.toRingHom.injective ((hf x).trans (skew_rule T x))


/-- The actual map from the skew rational function model with that
automorphism, with its precise image in Ω. -/
theorem K_fraction :
    ∃ σ : RFrac k C G α ≃+* RFrac k C G α,
      (∀ x, firstFrac k C G α (σ x) = (rho k C G α ^ 4) (firstFrac k C G α x)) ∧
      let _ := Skew.action σ.toRingHom
      ∃ f : (Skew.model (RFrac k C G α)).D →+* T.Ω,
        (∀ x, f (Skew.embed _ x) = smaller T x) ∧ f (Skew.indeterminate (RFrac k C G α)) = T.c ∧
        f.fieldRange = K T := by
  obtain ⟨σ,hs,he,hi,hg⟩ := K_skew T
  refine ⟨σ,hs,?_⟩
  let _ := Skew.action σ.toRingHom
  have hc (x : RFrac k C G α) :
      (T.c : T.Ω) * (smaller T).toRingHom x =
        (smaller T).toRingHom (SkewPolynomial.φ x) * T.c := by
    change _ = (smaller T).toRingHom ((σ.toRingHom ^ 1) x) * _
    rw [pow_one]
    exact (ad_eq_iff _ _ _).mp (he x)
  obtain ⟨f,hf,hx⟩ := Skew.extend_eval (smaller T).toRingHom (T.c : T.Ω) hc hi.nat
  refine ⟨f,hf,hx,?_⟩
  have h := congrArg (Subfield.map f) Skew.skew_generates
  rw [Subfield.map_top, RingHom.map_field_closure, Set.image_insert_eq, hx,
    ← Set.range_comp, show f ∘ Skew.embed _ = ⇑(smaller T) from funext hf] at h
  exact h.symm.trans hg.symm

omit [UniqueProds G] in
theorem w_generates (k C α : Type*) [Field k] [DivisionRing C] [Algebra k C] :
    letterField (rowsIncl k C α) (fun p => freeVar k C (Rows α) (.inr p)) = ⊤ := by
  apply top_unique
  rw [← freeVar_generates k C (Rows α)]
  apply Subfield.closure_mono
  rintro _ (⟨a,rfl⟩ | ⟨p | p,rfl⟩)
  · exact Or.inl ⟨_,rowsIncl_coeff _ _ _ a⟩
  · exact Or.inl ⟨_,rowsIncl_var _ _ _ p⟩
  · exact Or.inr ⟨_,rfl⟩

end

attribute [local instance] onRows onFirst onLetters onLetters_comm

theorem parameters_free_abelian (k C G α : Type*) [Field k] [DivisionRing C] [Algebra k C]
    [CommGroup G] [Module.Free ℤ (Additive G)] [MulAction G α] {ι : Type*}
    (v : ι → FreeGroup α) (hv : Representatives G v) :
    let _ := uniqueProds_of_free G
    let T := initialTower k C G α
    FreeLetters (coeff T) (fun p : ι × Bool =>
      if p.2 then (MulAut.conj T.s⁻¹ (U T (v p.1)) : T.Ω) else (U T (v p.1) : T.Ω)) := by
  let _ := uniqueProds_of_free G
  exact parameters_free (initialTower k C G α) v hv

/-- The choice of all nonidentity words in lines 550–551. -/
theorem all_words (G α : Type*) [Group G] [Subsingleton G] [MulAction G α] :
    Representatives G (fun v : {v : FreeGroup α // v ≠ 1} => v.val) where
  nontrivial v := v.prop
  stabilizer _ _ _ := Subsingleton.elim _ _
  separate i j g h := by
    rw [Subsingleton.elim g 1, one_word] at h
    exact Subtype.ext h

end FreeCenter.Initial
