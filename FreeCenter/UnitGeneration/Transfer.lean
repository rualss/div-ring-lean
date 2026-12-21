module

public import FreeCenter.UnitGeneration.Generation

/-! The transfer of a square root to the second quadratic piece,
`prop:Runits`, lines 1027–1032. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {A : Type u} [DivisionRing A] [Algebra k A]
  {D : Type*} [DivisionRing D] [Algebra k D]

theorem Grading.Even.conj_odd {G : Grading A} {s : Aˣ} (hs : G.Even s)
    {x : A} (hx : G.Odd x) : G.Odd (ad s x) := by
  rw [ad_apply']
  exact (hs.mul_odd hx).mul_even hs.inv

theorem Grading.Even.conj_even {G : Grading A} {s : Aˣ} (hs : G.Even s)
    {x : A} (hx : G.Even x) : G.Even (ad s x) := by
  rw [ad_apply']
  exact (hs.mul hx).mul hs.inv

namespace RootTransfer

open Term

def system (s r : A) : System A (Fin 3) where
  eqs := {(var 0*param s,var 1*var 0),(power (var 2*(1+var 1)) 2,param r)}
  neqs := {(var 0,0)}
  finite_eqs := (Set.finite_singleton _).insert _
  finite_neqs := Set.finite_singleton _

theorem solved (s r : A) (i : A →+* D) (x : Fin 3 → D) :
    (system s r).Solved i x ↔
      (x 0*i s = x 1*x 0 ∧ (x 2*(1+x 1))^2 = i r) ∧ x 0 ≠ 0 := by
  simp [system,System.Solved]

theorem descend {G : Grading A} (h : GradedEC k G)
    {s : A} (ho : G.Odd s) (ht : Transcendental k s) (r : Aˣ)
    {H : Grading D} (i : A →ₐ[k] D) (hi : G.Preserves H i.toRingHom)
    {a w : D} (ha : H.Even a) (hw : H.Odd w) (htw : Transcendental k w)
    (he : (a*(1+w))^2 = i r) :
    ∃ (y : Aˣ) (b J : A), y^2 = r ∧ (y : A) = b*(1+J) ∧
      G.Even b ∧ G.Odd J ∧ Transcendental k J := by
  obtain ⟨W,_,_,L,j,v,hj,hv,hc⟩ := odd_conj_extension (OddFactors.even_scalars h.1 hi)
    ((transcendental_map_iff i).mpr ht) htw (hi.odd ho) hw
  let x : Fin 3 → W := ![v,j w,j a]
  let p : Fin 3 → Option Bool := ![some false,some true,some false]
  have hs : (system s r).Solved (j.comp i).toRingHom x := by
    apply (solved ..).mpr
    refine ⟨⟨(ad_eq_iff ..).mp hc,?_⟩,v.ne_zero⟩
    change (j a * (1+j w))^2 = j (i r)
    rw [← he,map_pow,map_mul,map_add,map_one]
  have hp : L.Matches p x := by
    intro l b hb
    fin_cases l
    · obtain rfl : false = b := Option.some.inj hb; exact hv
    · obtain rfl : true = b := Option.some.inj hb; exact hj.odd hw
    · obtain rfl : false = b := Option.some.inj hb; exact hj.even ha
  obtain ⟨z,hz,hz'⟩ := h.transfer _ (centralOver_algHom (j.comp i)) (hi.comp hj) _ _ _ hs hp
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (solved ..).mp hz
  let u := Units.mk0 _ h₃
  have hc' : ad u s = z 1 := (ad_eq_iff ..).mpr h₁
  have h₄ : Transcendental k (z 1) := hc' ▸ (transcendental_map_iff (adAlg k u)).mpr ht
  change (z 2 * (1+z 1))^2 = (r : A) at h₂
  have hn : z 2 * (1+z 1) ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0)] at h₂
    exact r.ne_zero h₂.symm
  exact ⟨Units.mk0 _ hn,z 2,z 1,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h₂),
    rfl,hz' 2 false rfl,hz' 1 true rfl,h₄⟩

end RootTransfer
end
end FreeCenter
