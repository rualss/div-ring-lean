module

public import FreeCenter.UnitGeneration.Odd

/-! A three-variable graded system giving all the elements 1+z
required by `lem:Bunits`, including algebraic z and characteristic two. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {A : Type u} [DivisionRing A] [Algebra k A]
  {D : Type*} [DivisionRing D] [Algebra k D]

namespace OddFactors

variable {G : Grading A}

theorem factor {x z : A} (hx : G.Odd x) (hz : G.Odd z) (hn : 1-x*z ≠ 0) :
    let y := (1-x*z)⁻¹*(z-x)
    G.Odd y ∧ ∃ e, G.Even e ∧ (1+x)*e*(1+y) = 1+z := by
  let d := 1-x*z
  let y := d⁻¹*(z-x)
  have he : G.Even d := G.even.sub_mem G.even.one_mem (hx.mul hz)
  have hi : G.Even (1-x*x) := G.even.sub_mem G.even.one_mem (hx.mul hx)
  have ho : G.Odd (z-x) := by rw [Grading.Odd,map_sub,hz,hx]
  refine ⟨he.inv.mul_odd ho,(1-x*x)⁻¹*d,hi.inv.mul he,?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx.ne_one.symm)
  have hl : (1-x)*(1+x) = 1-x*x := by rw [sub_mul,one_mul,mul_add,mul_one,add_comm 1,add_sub_add_left_eq_sub]
  rw [← mul_assoc,← mul_assoc,hl,mul_inv_cancel_left₀ (sub_ne_zero.mpr hx.square_ne.symm),
    mul_add d,mul_one,mul_inv_cancel_left₀ hn]
  rw [sub_mul,one_mul,mul_add,mul_one]
  unfold d
  abel

theorem two_free (hk : ∀ a : k, G.Even (algebraMap k A a)) {z : A} (hz : G.Odd z) :
    ∃ (W : Type (max u v)) (_ : DivisionRing W) (_ : Algebra k W)
      (H : Grading W) (i : A →ₐ[k] W) (x y e : W),
      G.Preserves H i.toRingHom ∧ H.Odd x ∧ H.Odd y ∧ H.Even e ∧
      Transcendental k x ∧ Transcendental k y ∧ (1+x)*e*(1+y) = 1+i z := by
  let i := freeCoeff k A Unit
  let x := freeVar k A Unit ()
  obtain ⟨H,hi,hx⟩ := Grading.free_extension G hk (fun _ : Unit => true)
  have ho : H.Odd x := hx ()
  have h : FreeLetters i (fun _ : Unit => x) := freeVar_free _ _ _
  obtain ⟨hn,hy⟩ := h.linear_fraction hz.square_ne
  obtain ⟨hy',e,he,hf⟩ := factor ho (hi.odd hz) hn
  exact ⟨_,inferInstance,inferInstance,H,i,_,_,e,hi,ho,hy',he,h.transcendental (),
    hy.transcendental (),hf⟩

theorem even_scalars {H : Grading D} (hk : ∀ a : k, G.Even (algebraMap k A a))
    {i : A →ₐ[k] D} (hi : G.Preserves H i.toRingHom) (a : k) :
    H.Even (algebraMap k D a) := by rw [← i.commutes]; exact hi.even (hk _)

/-- Make two even conjugators, retaining the existing grading throughout. -/
theorem factor_extension (hk : ∀ a : k, G.Even (algebraMap k A a))
    {z J : A} (hz : G.Odd z) (ho : G.Odd J) (ht : Transcendental k J) :
    ∃ (W : Type (max u v)) (_ : DivisionRing W) (_ : Algebra k W)
      (H : Grading W) (i : A →ₐ[k] W) (a b d : W),
      G.Preserves H i.toRingHom ∧ H.Even a ∧ H.Even b ∧ H.Even d ∧
      a*i (1+J)*b*i (1+J)*d = i (1+z) := by
  obtain ⟨W,_,_,H,i,x,y,e,hi,hx,hy,he,hxt,hyt,hf⟩ := two_free hk hz
  have hw := even_scalars hk hi
  obtain ⟨U,_,_,K,j,u,hj,hu,hu'⟩ :=
    odd_conj_extension hw ((transcendental_map_iff i).mpr ht) hxt (hi.odd ho) hx
  obtain ⟨V,_,_,M,l,v,hl,hv,hv'⟩ := odd_conj_extension (even_scalars hw hj)
    ((transcendental_map_iff (j.comp i)).mpr ht) ((transcendental_map_iff j).mpr hyt)
    (hj.odd (hi.odd ho)) (hj.odd hy)
  let m := l.comp (j.comp i)
  let r := umap l u
  have h₁ : (r : V) * m (1+J) * (r : V)⁻¹ = l (j (1+x)) := by
    rw [← ad_apply', map_add m,map_one,map_add j,map_one,map_add,map_one,map_add,map_one]
    rw [show ad r (m J) = l (j x) from by
      exact (ad_map l u (j (i J))).symm.trans (congrArg l hu')]
  have h₂ : (v : V) * m (1+J) * (v : V)⁻¹ = l (j (1+y)) := by
    rw [← ad_apply',map_add m,map_one,map_add,map_one,
      show ad v (m J) = _ from hv',map_add j,map_one,map_add,map_one]
  have hr : M.Even r := hl.even hu
  refine ⟨V,inferInstance,inferInstance,M,m,r,(r : V)⁻¹ * l (j e) * v,(v : V)⁻¹,
    hi.comp (hj.comp hl),hr,(hr.inv.mul (hl.even (hj.even he))).mul hv,hv.inv,?_⟩
  calc
    _ = ((r : V) * m (1+J) * (r : V)⁻¹) * l (j e) * ((v : V) * m (1+J) * (v : V)⁻¹) :=
      by simp only [mul_assoc]
    _ = _ := by
      rw [h₁,h₂,← map_mul,← map_mul,← map_mul,← map_mul,hf,← map_one i,← map_add]
      rfl

open Term

theorem descend (h : GradedEC k G) {z J : A} (hz : G.Odd z)
    (ho : G.Odd J) (ht : Transcendental k J) :
    ∃ a b d : A, G.Even a ∧ G.Even b ∧ G.Even d ∧ a*(1+J)*b*(1+J)*d = 1+z := by
  obtain ⟨W,_,_,H,i,a,b,d,hi,ha,hb,hd,he⟩ := factor_extension h.1 hz ho ht
  let S : System A (Fin 3) :=
    ⟨{(var 0*param (1+J)*var 1*param (1+J)*var 2,param (1+z))},∅,
      Set.finite_singleton _,Set.finite_empty⟩
  let p (_ : Fin 3) := some false
  let x : Fin 3 → W := ![a,b,d]
  have hs : S.Solved i.toRingHom x := by
    simpa only [S,System.Solved,Set.forall_mem_singleton,eval_mul,eval_param,eval_var,
      Set.forall_mem_empty, and_true] using! he
  have hp : H.Matches p x := by
    intro j c hc
    obtain rfl : false = c := Option.some.inj hc
    fin_cases j
    · exact ha
    · exact hb
    · exact hd
  obtain ⟨y,hy,hp'⟩ := h.transfer _ (centralOver_algHom i) hi _ _ _ hs hp
  exact ⟨y 0,y 1,y 2,hp' _ false rfl,hp' _ false rfl,hp' _ false rfl,hy.1 _ rfl⟩

end OddFactors
end
end FreeCenter
