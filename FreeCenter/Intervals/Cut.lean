module

public import FreeCenter.Intervals.Piece

/-! Graded embeddings with the same center of reflection and
restriction to a stable coefficient field (`con:segments`). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

namespace Piece

variable {k : Type v} [Field k] {P : Piece.{u} k} {Q : Piece.{w} k} {R : Piece.{z} k}

/-- A same-center inclusion, keeping the odd unit. -/
structure Arrow (P : Piece.{u} k) (Q : Piece.{w} k) where
  d : P.D →ₐ[k] Q.D
  e : P.E →ₐ[k] Q.E
  inc : ∀ a, d (P.inc a) = Q.inc (e a)
  odd : umap d P.s = Q.s

namespace Arrow

def id (P : Piece.{u} k) : Arrow P P :=
  ⟨AlgHom.id _ _, AlgHom.id _ _, fun _ => rfl, rfl⟩

def comp (g : Arrow Q R) (f : Arrow P Q) : Arrow P R :=
  ⟨g.d.comp f.d,g.e.comp f.e,fun a => by simp only [AlgHom.comp_apply,f.inc,g.inc],
    by rw [umap_comp,f.odd,g.odd]⟩

variable (f : Arrow P Q)

theorem odd_val : f.d P.s = Q.s := congrArg Units.val f.odd

theorem graded : P.G.Preserves Q.G f.d.toRingHom := by
  intro x
  obtain ⟨⟨a,b⟩,rfl,_⟩ := P.decomposition x
  change Q.G.proj (f.d (P.inc a + P.inc b * P.s)) = f.d (P.G.proj (P.inc a + P.inc b * P.s))
  rw [(P.G.parts_unique (P.isEven a) ((P.isEven b).mul_odd P.odd)).2,
    map_add, map_mul, f.inc, f.inc, f.odd_val]
  exact (Q.G.parts_unique (Q.isEven _) ((Q.isEven _).mul_odd Q.odd)).2

theorem theta (a : P.E) : f.e (P.θ a) = Q.θ (f.e a) := by
  apply Q.injective
  rw [← f.inc, P.inc_theta, ad_map, f.inc, Q.inc_theta]
  exact congrArg (fun u => ad u _) f.odd

theorem theta_inv (a : P.E) : f.e (P.θ.symm a) = Q.θ.symm (f.e a) := by
  apply Q.θ.injective
  rw [← f.theta, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

theorem unit_inc (a : P.Eˣ) : umap f.d (umap P.inc a) = umap Q.inc (umap f.e a) :=
  Units.ext (f.inc _)

theorem square : umap f.e P.c = Q.c := by
  apply umap_injective Q.inc
  rw [← f.unit_inc, P.inc_c, Q.inc_c,map_pow,f.odd]

theorem reflect (a : P.Eˣ) : umap f.e (P.reflect a) = Q.reflect (umap f.e a) :=
  Units.ext (f.theta _)

theorem inverse (a : P.Eˣ) : umap f.e (P.inverse a) = Q.inverse (umap f.e a) :=
  Units.ext (f.theta_inv _)

/-- It suffices to give the graded map and its value at s. -/
theorem of_graded (d : P.D →ₐ[k] Q.D) (h : P.G.Preserves Q.G d.toRingHom)
    (hs : umap d P.s = Q.s) : ∃ f : Arrow P Q, f.d = d := by
  obtain ⟨e,he⟩ := factor_alg Q.inc (d.comp P.inc) fun a =>
    Q.even.symm ▸ (show d (P.inc a) ∈ Q.G.even from h.even (P.isEven a))
  exact ⟨⟨d,e,fun a => DFunLike.congr_fun he.symm a,hs⟩,rfl⟩

end Arrow

section Full

variable {B : Type u} [DivisionRing B] [Algebra k B]

/-- The full piece at a singleton or in a graded extension. -/
abbrev full (G : Grading B) (hk : ∀ a : k, G.Even (algebraMap k B a))
    (s : Bˣ) (hs : G.Odd s) : Piece.{u} k :=
  let _ := ((algebraMap k B).codRestrict G.even hk).toAlgebra'
    (fun c y => Subtype.ext (Algebra.commutes c (y : B)))
  { E := G.even
    D := B
    inc := { toRingHom := G.even.subtype, commutes' := fun _ => rfl }
    G := G
    even := Subfield.fieldRange_subtype _
    s := s
    odd := hs }

end Full

end Piece

namespace StableEven

variable {k : Type v} [Field k] {A D : Type u} [DivisionRing A] [DivisionRing D]
  [Algebra k A] [Algebra k D] {G : Grading D} {s : Dˣ} {i : A →ₐ[k] D}
  (h : StableEven G s i.toRingHom.fieldRange)

def field (i : A →ₐ[k] D) (s : Dˣ) := Subfield.closure (insert (s : D) (Set.range i))

theorem mem_field (i : A →ₐ[k] D) (s : Dˣ) (a : A) : i a ∈ field i s :=
  Subfield.subset_closure (Or.inr ⟨_,rfl⟩)

theorem mem_s (i : A →ₐ[k] D) (s : Dˣ) : (s : D) ∈ field i s :=
  Subfield.subset_closure (Set.mem_insert _ _)

instance algebra (i : A →ₐ[k] D) (s : Dˣ) : Algebra k (field i s) :=
  ((algebraMap k D).codRestrict (field i s) (fun a =>
    (i.commutes a) ▸ mem_field i s (algebraMap k A a))).toAlgebra'
      (fun a y => Subtype.ext (Algebra.commutes a (y : D)))

def inclusion (i : A →ₐ[k] D) (s : Dˣ) : field i s →ₐ[k] D where
  toRingHom := (field i s).subtype
  commutes' _ := rfl

def put (i : A →ₐ[k] D) (s : Dˣ) : A →ₐ[k] field i s where
  toRingHom := i.toRingHom.codRestrict _ (mem_field i s)
  commutes' a := Subtype.ext (i.commutes a)

def letter (i : A →ₐ[k] D) (s : Dˣ) : (field i s)ˣ :=
  Units.mk0 ⟨s,mem_s i s⟩ (fun he => s.ne_zero (congrArg Subtype.val he))

include h in
theorem grading : ∃ H : Grading (field i s), H.Preserves G (field i s).subtype := by
  apply G.restrict
  intro z
  rw [Subfield.fieldRange_subtype]
  obtain ⟨a,ha,b,hb,hz⟩ := (h.closure_iff _).mp z.prop
  change G.proj z.val ∈ field i s
  rw [← hz, (G.parts_unique (h.even ha) ((show G.Even b from h.even hb).mul_odd h.odd)).2]
  exact mul_mem (Subfield.subset_closure (Or.inr hb)) (mem_s _ _)

include h in
theorem exact_even (H : Grading (field i s)) (hh : H.Preserves G (field i s).subtype) :
    (put i s).toRingHom.fieldRange = H.even := by
  ext z
  have he : z ∈ H.even ↔ z.val ∈ G.even := by
    change H.proj z = 0 ↔ G.proj ((field i s).subtype z) = 0
    rw [hh, map_eq_zero_iff _ (field i s).subtype.injective]
  rw [he,RingHom.mem_fieldRange]
  constructor
  · rintro ⟨a,rfl⟩
    exact h.even (range_self i a)
  · intro hz
    obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp (show z.val ∈ i.toRingHom.fieldRange from
      h.intersection ▸ (show z.val ∈ (field i s ⊓ G.even) from ⟨z.prop,hz⟩))
    exact ⟨_,Subtype.ext ha⟩

/-- Cut down a graded division ring, keeping the specified even ring
as the actual coefficient type. -/
abbrev cut : Piece.{u} k where
  E := A
  D := field i s
  inc := put i s
  G := h.grading.choose
  even := h.exact_even _ h.grading.choose_spec
  s := letter i s
  odd := (field i s).subtype.injective
    ((h.grading.choose_spec (letter i s)).symm.trans h.odd)

def embed : h.cut.D →ₐ[k] D := inclusion i s

theorem embed_even (x : A) : h.embed (h.cut.inc x) = i x := rfl
theorem embed_s : umap h.embed h.cut.s = s := Units.ext rfl
theorem embed_graded : h.cut.G.Preserves G h.embed.toRingHom := h.grading.choose_spec


/-- A graded embedding respecting the selected even subring factors
through the cut. Only its action on even elements and on s is needed. -/
theorem factor {P : Piece.{w} k} (d : P.D →ₐ[k] D)
    (hs : umap d P.s = s) (he : ∀ a, d (P.inc a) ∈ i.toRingHom.fieldRange) :
    ∃ f : P.Arrow h.cut, h.embed.comp f.d = d ∧ i.comp f.e = d.comp P.inc := by
  obtain ⟨e,he'⟩ := factor_alg i (d.comp P.inc) he
  have he'' (a) : d (P.inc a) = i (e a) := DFunLike.congr_fun he'.symm a
  have hr (x : P.D) : d x ∈ h.embed.toRingHom.fieldRange := by
    obtain ⟨⟨a,b⟩,rfl,_⟩ := P.decomposition x
    change d (P.inc a + P.inc b * P.s) ∈ h.embed.toRingHom.fieldRange
    rw [map_add, map_mul, he'', he'', show d P.s = (s : D) from congrArg Units.val hs]
    change _ ∈ (field i s).subtype.fieldRange
    rw [Subfield.fieldRange_subtype]
    exact add_mem (mem_field _ _ _) (mul_mem (mem_field _ _ _) (mem_s _ _))
  obtain ⟨g,hg⟩ := factor_alg h.embed d hr
  have hi : Function.Injective h.embed := h.embed.toRingHom.injective
  refine ⟨⟨g,e,fun a => hi ?_,umap_injective h.embed ?_⟩,hg,he'⟩
  · rw [← AlgHom.comp_apply,hg,he'',h.embed_even]
  · rw [← umap_comp,hg,hs,h.embed_s]

theorem embed_theta (x : A) : i (h.cut.θ x) = ad s (i x) := by
  rw [← h.embed_even, h.cut.inc_theta, ad_map, h.embed_even]
  exact congrArg (fun u => ad u _) h.embed_s

theorem embed_square : umap i h.cut.c = s^2 := by
  apply Units.ext
  rw [umap_val,← h.embed_even,h.cut.square,map_mul,show h.embed h.cut.s = (s : D)
    from rfl,pow_two,Units.val_mul]

end StableEven
end
end FreeCenter
