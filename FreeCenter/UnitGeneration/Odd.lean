module

public import FreeCenter.Module.TwoSides

/-! Generating the quadratic pieces. For `lem:Bunits` use a free
odd letter in place of the auxiliary central variable. Both factors
are transcendental by a reversible linear fractional substitution. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {A : Type u} [DivisionRing A] [Algebra k A]
  {D : Type*} [DivisionRing D] [Algebra k D]

theorem Grading.Odd.ne_one {G : Grading A} {x : A} (h : G.Odd x) : x ≠ 1 :=
  fun he => (show G.Even 1 from G.one).not_odd one_ne_zero (he ▸ h)

theorem Grading.Odd.one_add_ne {G : Grading A} {x : A} (h : G.Odd x) : 1 + x ≠ 0 :=
  fun he => h.neg.ne_one (by rw [eq_neg_of_add_eq_zero_right he,neg_neg])

theorem Grading.Odd.square_ne {G : Grading A} {x : A} (h : G.Odd x) : x*x ≠ 1 := by
  intro he
  have hh : (1+x)*(1-x) = 0 := by
    rw [add_mul,one_mul,mul_sub,mul_one,he,← add_sub_assoc,sub_add_cancel,sub_self]
  exact h.ne_one (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h.one_add_ne)).symm

namespace FreeLetters

variable {i : A →ₐ[k] D} {x : D}

theorem one_sub_left_ne (h : FreeLetters i (fun _ : Unit => x)) (a : A) : 1-i a*x ≠ 0 := by
  by_cases hn : a = 0
  · simp [hn]
  intro he
  have hi := (map_ne_zero_iff i i.toRingHom.injective).mpr hn
  apply h.not_coeff () a⁻¹
  rw [map_inv₀,← inv_mul_cancel_left₀ hi x,← sub_eq_zero.mp he,mul_one]

/-- The transformation X ↦ (1−Xz)⁻¹(z−X) over the whole coefficient
ring, with no centrality hypothesis on z. -/
theorem linear_fraction (h : FreeLetters i (fun _ : Unit => x)) {z : A} (hz : z*z ≠ 1) :
    1 - x*i z ≠ 0 ∧ FreeLetters i (fun _ : Unit => (1 - x*i z)⁻¹ * (i z - x)) := by
  let c := freeCoeff k A Unit
  let t := freeVar k A Unit ()
  have ht : FreeLetters c (fun _ : Unit => t) := by
    exact freeVar_free k A Unit
  let y := (c z - t)*(1 - c z*t)⁻¹
  have hy : (1-y*c z)*t = c z - y := by
    have hh : y * (1 - c z*t) = c z - t := inv_mul_cancel_right₀ (ht.one_sub_left_ne z) _
    rw [mul_sub,mul_one,← mul_assoc] at hh
    rw [sub_mul,one_mul]
    rw [sub_eq_sub_iff_add_eq_add,add_comm]
    exact sub_eq_sub_iff_add_eq_add.mp hh
  have hn : 1-y*c z ≠ 0 := by
    intro he
    rw [he,zero_mul,eq_comm,sub_eq_zero] at hy
    rw [← hy,← map_mul,sub_eq_zero,← map_one c] at he
    exact hz (c.toRingHom.injective he.symm)
  let a := fun _ : Unit => x
  let b := fun _ : Unit => y
  have hc := linked_coeff i c a b
  have hx := linked_letter i c a b ()
  have hu := (Linked.one _ _).add (hx.mul (hc z)).neg
  have hv := (hc z).add hx.neg
  simp only [← sub_eq_add_neg, a, b] at hu hv
  refine ⟨(hu.unit_of_specialization h.inverts (isUnit_iff_ne_zero.mpr hn)).ne_zero,?_⟩
  apply FreeLetters.of_linked h.inverts hc _ ht.inverts
  intro j
  have he := (hu.inv_of_specialization h.inverts hn).mul hv
  rw [← hy,inv_mul_cancel_left₀ hn] at he
  exact he

end FreeLetters

theorem odd_conj_extension {G : Grading A} (hk : ∀ a : k, G.Even (algebraMap k A a))
    {x y : A} (hx : Transcendental k x) (hy : Transcendental k y) (ho : G.Odd x) (ho' : G.Odd y) :
    ∃ (W : Type u) (_ : DivisionRing W) (_ : Algebra k W)
      (H : Grading W) (f : A →ₐ[k] W) (v : Wˣ), G.Preserves H f.toRingHom ∧
        H.Even v ∧ ad v (f x) = f y := by
  obtain ⟨a,ha⟩ := rational_embedding hx
  obtain ⟨b,hb⟩ := rational_embedding hy
  obtain ⟨W,_,_,H,f,v,hf,hv,he⟩ :=
    (conjugate_prescribed hk a b (fun _ => true) (ratFunc_generated k)
      (by rintro _ rfl; rw [ha,hb]; exact ⟨ho,ho'⟩)).1
  exact ⟨W,inferInstance,inferInstance,H,f,v,hf,hv,by rw [← ha,he,hb]⟩

end
end FreeCenter
