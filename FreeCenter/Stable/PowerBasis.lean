module

public import FreeCenter.Stable.PowerClasses

/-! The displayed basis modulo R(t^q−1) in the proof of
`thm:ring`(b), lines 1434–1435. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

open Amalgam

namespace Twins

variable {k : Type v} [Field k] (T : Twins.{u} k)


namespace PowerClasses

variable (q : ℕ)

local notation "f" => (T.t : T.R)^q - 1
local notation "U" => Ideal.span ({f} : Set T.R)
local notation "V" => T.R ⧸ U


open Multiplicative

attribute [local instance] Twins.shiftAction

theorem word_image (j : ℤ) (b : Bool) :
    T.ofR (word T j b) = (T.tD : T.D)^j * (if b then (T.sD : T.D) else 1) := by
  rw [← T.inR_val,word,map_mul,map_zpow,Units.val_mul,Units.val_zpow_eq_zpow_val]
  cases b <;> simp [sD,tD]

theorem covers_poly (hq : 0 < q) (b : Bool) (x : T.Laurent) :
    let _ := T.quotientScalars f
    ∃ r : T.R, T.ofR r = T.poly x * (if b then (T.sD : T.D) else 1) ∧
      (U).mkQ r ∈ Submodule.span T.E (Set.range (family T q)) := by
  let _ := T.quotientScalars f
  induction x using SkewMonoidAlgebra.induction_on' with
  | single j a =>
    refine ⟨T.i a * (word T j.toAdd b : T.R),?_,?_⟩
    · change T.ofR _ = T.poly (SkewMonoidAlgebra.single (ofAdd j.toAdd) a) * _
      rw [map_mul,word_image,T.poly_single,mul_assoc]
      rfl
    · have he : (U).mkQ (T.i a * (word T j.toAdd b : T.R)) =
          a • value T q b j.toAdd := map_smul (U).mkQ (T.i a) _
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (residue T q hq b _))
  | add x y hx hy =>
    obtain ⟨a,ha,ha'⟩ := hx
    obtain ⟨c,hc,hc'⟩ := hy
    exact ⟨a+c,by rw [map_add,ha,hc,map_add,add_mul],by rw [map_add]; exact add_mem ha' hc'⟩

theorem spans (hq : 0 < q) :
    let _ := T.quotientScalars f
    ⊤ ≤ Submodule.span T.E (Set.range (family T q)) := by
  let _ := T.quotientScalars f
  dsimp only
  intro x _
  obtain ⟨r,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨⟨a,b⟩,he,_⟩ := T.R_decomposition r
  obtain ⟨y,hy,hy'⟩ := covers_poly T q hq false a
  obtain ⟨z,hz,hz'⟩ := covers_poly T q hq true b
  have hr : r = y + z := by
    apply T.full.injective
    rw [map_add,hy,hz,← he]
    simp
  rw [hr,Submodule.Quotient.mk_add]
  exact add_mem hy' hz'

theorem basis (h : T.Rich) (hq : 0 < q) :
    let _ := T.quotientScalars f
    ∃ b : Module.Basis (Fin q × Bool) T.E (V), ∀ i ε,
      b (i,ε) = (U).mkQ ((T.t : T.R)^i.val * if ε then (T.s : T.R) else 1) := by
  let _ := T.quotientScalars f
  obtain ⟨ha,hd⟩ := T.power_sub h q hq
  have hc : Fintype.card (Fin q × Bool) = Module.finrank T.E (V) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,(T.left_codimension ha).2,hd,mul_comm]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank (family T q) (spans T q hq) hc,?_⟩
  intro i ε
  simp only [coe_basisOfTopLeSpanOfCardEqFinrank,family,value,word,zpow_natCast,
    Units.val_mul,Units.val_pow_eq_pow_val]
  cases ε <;> rfl

end PowerClasses
end Twins
end
end FreeCenter
