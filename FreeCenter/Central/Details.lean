module

public import FreeCenter.Central.Center

/-! The two additional observations of `cor:center`, lines 1070–1074.
Nonidentity dihedral motions act outerly, and the indicated sequence
of principal left ideals is strictly decreasing. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

variable {k : Type v} [Field k] {ι : Type w}

namespace Limits

variable {S : Start.{u,v,w} k ι} {I : IntervalChain S} (L : Limits I) [Nonempty ι]

theorem outer_motions (i : ℤ) (b : Bool) (hn : i ≠ 0 ∨ b = true) :
    ¬ ∃ d : L.Eˣ, ∀ x : L.E, (L.σ ^ i) (if b then L.τ x else x) = ad d x := by
  rintro ⟨d,h⟩
  have he (x : L.E) : ad d⁻¹ ((L.σ ^ i) (if b then L.τ x else x)) = x := by
    rw [h,← ad_mul,inv_mul_cancel,ad_one]
  cases b with
  | false =>
    exact (hn.resolve_right (by decide)) (L.no_translation Set.finite_empty i d⁻¹ (fun x _ => he x))
  | true => exact L.no_reflection Set.finite_empty i d⁻¹ (fun x _ => he x)

end Limits

theorem Twins.descending (T : Twins.{u} k) :
    StrictAnti (fun n : ℕ => Ideal.span ({T.δ^n} : Set T.R)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  refine lt_of_le_not_ge ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_span_singleton'.mpr ⟨T.δ,(pow_succ' _ _).symm⟩)) ?_
  intro h
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp ((Ideal.span_singleton_le_iff_mem _).mp h)
  rw [pow_succ',← mul_assoc] at hr
  have he := mul_right_cancel₀ (pow_ne_zero n T.delta_ne) (hr.trans (one_mul _).symm)
  exact T.delta_nonunit (IsUnit.of_mul_eq_one_right r he)

end
end FreeCenter
