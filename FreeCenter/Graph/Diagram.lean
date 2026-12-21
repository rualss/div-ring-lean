module

public import FreeCenter.Graph.Representatives

/-! The infinite diagram from lines 1229–1232 of `thm:graph`.
It can be included as one countable extension of the point. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section


namespace Piece

variable {k C : Type*} [Field k] [DivisionRing C] [Algebra k C] {P : Piece.{u} k}

/-- Realize a whole shift, preserving the full graded point and even
parity of the conjugating element. -/
theorem extend_shift [Countable P.E] {i : C →ₐ[k] P.D} (hi : ∀ a, P.G.Even (i a))
    (p : ℤ → P.Dˣ) (heven : ∀ n, P.G.Even (p n)) (hp : FreeLetters i (fun j => (p j : P.D))) :
    ∃ (R : Ext P) (u : R.Q.Dˣ), R.Q.G.Even u ∧
      ∀ n : ℤ, MulAut.conj u (umap R.i.d (p n)) = umap R.i.d (p (n+1)) := by
  let X := FreeField k C ℤ
  have hp' : FreeLetters i (fun j : ℤ => (p (j+1) : P.D)) :=
    hp.reindex (fun j => j+1) (fun _ _ h => add_right_cancel h)
  let a := hp.lift
  let b := hp'.lift
  have he (f : X →ₐ[k] P.D) (hf : ∀ t, f (freeCoeff k C ℤ t) = i t)
      (hx : ∀ n, P.G.Even (f (freeVar k C ℤ n))) :
      (Grading.trivial X).Preserves P.G f.toRingHom := by
    have hh := Grading.even_image (f := f) (G := P.G) (fun t => (hf t).symm ▸ hi t) hx
    exact fun x => (hh x).trans (map_zero f).symm
  have ha := he a hp.lift_coeff (fun n => (hp.lift_letter n).symm ▸ heven n)
  have hb := he b hp'.lift_coeff (fun n => (hp'.lift_letter n).symm ▸ heven _)
  obtain ⟨W,_,_,G,f,v,hf,hv,he'⟩ := graded_conj_extension a b ha hb
  obtain ⟨Q,hQ,j,l,y,hj,hy,hl⟩ := countable_part f.toRingHom (centralOver_algHom f) hf
    (fun _ : Unit => (v : W))
  have hz : l (y ()) = v := congrFun hy ()
  let u := Units.mk0 _ (show y () ≠ 0 from fun e => v.ne_zero (hz.symm.trans (e ▸ map_zero _)))
  refine ⟨⟨Q,j⟩,u,l.injective ?_,fun n => Units.ext (l.injective ?_)⟩
  · rw [← hl,map_zero,show l u = _ from hz]; exact hv
  · have hh := he' (freeVar k C ℤ n)
    rw [show a _ = _ from hp.lift_letter n,show b _ = _ from hp'.lift_letter n] at hh
    change l (ad u (j.d (p n))) = l (j.d (p (n+1)))
    rw [ad_apply',map_mul,map_mul,map_inv₀,show l u = _ from hz]
    have hl' (x) : l (j.d x) = f x := DFunLike.congr_fun hj _
    rw [hl',hl',← ad_apply']
    exact hh

end Piece

namespace Initial

open SkewGroup FreeAction

attribute [local instance] onRows onFirst onLetters onLetters_comm

variable {k C G α : Type*} [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
  [UniqueProds G] [MulAction G α] (T : Tower (rho k C G α))


local instance : Algebra k (point T).E := (point T).algE

def r0 : FreeGroup α →* (CoeffField k C G α)ˣ where
  toFun := R0 T
  map_one' := umap_injective (coeff T) (by rw [R0_eq,map_one,map_one])
  map_mul' a b := umap_injective (coeff T)
    (by rw [R0_eq,map_mul,map_mul,R0_eq,R0_eq])

theorem coeff_r0 (a) : umap (coeff T) (r0 T a) = r T 0 a := R0_eq ..

theorem r0_of (a : α) :
    (r0 T (FreeGroup.of a) : CoeffField k C G α) = firstCoeff k C G α (freeVar k C (Row α) (0,a)) := by
  apply (coeff T).toRingHom.injective
  change coeff T _ = coeff T _
  rw [← umap_val,coeff_r0,coeff_first,rowsIncl_var]
  unfold r mapUnits
  rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
  rfl

theorem r0_free {ι : Type*} (p : ι → α) (hp : Function.Injective p) :
    FreeLetters (originalC k C G α) (fun n => (r0 T (FreeGroup.of (p n)) : CoeffField k C G α)) := by
  simp only [r0_of]
  exact (freeLetters_map_iff (firstCoeff k C G α) (freeCoeff k C (Row α)) _).mpr
    ((freeVar_free k C (Row α)).reindex (fun n => (0,p n)) (fun _ _ h => hp (Prod.mk.inj h).2))

def z0 (k C G α : Type*) [Field k] [DivisionRing C] [Algebra k C] [CommGroup G]
    [UniqueProds G] [MulAction G α] (g : G) : (CoeffField k C G α)ˣ := coeffShifts k C G α (g,1)

theorem coeff_z0 (g) : umap (coeff T) (z0 k C G α g) = perms T g := by
  apply Units.ext
  rw [umap_val,z0,coeff_shifts]
  change (↑(perms T g * T.c ^ (0 : ℤ)) : T.Ω) = _
  rw [zpow_zero,mul_one]

theorem z0_y (g) : Commute T.y (umap (coeff T) (z0 k C G α g)) := by
  rw [coeff_z0]
  apply Units.ext
  exact (ad_eq_iff ..).mp ((T.y_action (permUnits k C G α g)).trans (by rw [rho_perm]; rfl))

theorem move_r0 (g : G) (a : α) :
    MulAut.conj (z0 k C G α g) (r0 T (FreeGroup.of a)) = r0 T (FreeGroup.of (g • a)) := by
  apply Units.ext
  rw [← ad_unit,r0_of,r0_of]
  apply (coeff T).toRingHom.injective
  change coeff T _ = coeff T _
  rw [ad_map,show Units.map (coeff T).toRingHom.toMonoidHom (z0 k C G α g) = _ from
    coeff_z0 T g,coeff_first,coeff_first,
    rowsIncl_var,rowsIncl_var,perm_action,onLetters_var]
  rfl

end Initial
end
end FreeCenter
