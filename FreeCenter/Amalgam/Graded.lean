module

public import FreeCenter.Amalgam.Algebra
public import FreeCenter.GradingConstruction
public import FreeCenter.GradedLimit

/-! Graded amalgamation in `base:cohn`, with applications to
`lem:conj`, `lem:reflect`, and `prop:limit`(d). -/

@[expose] public section

namespace FreeCenter

universe u v w

namespace Amalgam

section Ring

variable {K A B : Type*} [Ring K] [Ring A] [Ring B] {f : K →+* A} {g : K →+* B}
  {P : Grading K} {G : Grading A} {H : Grading B}

/-- Compatible gradings extend across the ring coproduct, even over
a noncentral common graded ring. -/
theorem grading (hf : P.Preserves G f) (hg : P.Preserves H g) :
    ∃ L : Grading (Product f g), G.Preserves L (left f g) ∧ H.Preserves L (rightMap f g) := by
  let a := G.encode (left f g)
  let b := H.encode (rightMap f g)
  have he (c : K) : a (f c) = b (g c) := by
    unfold a b
    rw [Grading.encode_apply, Grading.encode_apply, G.sign_apply, H.sign_apply,
      hf, hg, map_sub, map_sub, map_sub, map_sub, identify, identify]
  let F := lift a b he
  have ha (x) : F (left f g x) = G.encode (left f g) x := lift_left a b he x
  have hb (x) : F (rightMap f g x) = H.encode (rightMap f g) x := lift_right a b he x
  have hs (x) : Grading.Splits F x := by
    induction x using induction f g with
    | l x => exact Grading.splits_of_encode G _ ha x
    | r x => exact Grading.splits_of_encode H _ hb x
    | mul x y hx hy => exact hx.mul hy
    | add x y hx hy => exact hx.add hy
  exact ⟨Grading.ofSplits F hs, Grading.preserves_of_encode F hs G _ ha,
    Grading.preserves_of_encode F hs H _ hb⟩

end Ring

variable {K : Type u} {A : Type v} {B : Type w} [DivisionRing K] [DivisionRing A]
  [DivisionRing B] {f : K →+* A} {g : K →+* B}
  {P : Grading K} {G : Grading A} {H : Grading B}

/-- The grading survives inversion of full matrices. -/
theorem graded_fractions (hf : P.Preserves G f) (hg : P.Preserves H g) :
    ∃ L : Grading (model f g).D, G.Preserves L (inLeft f g) ∧ H.Preserves L (inRight f g) := by
  obtain ⟨L, hl, hr⟩ := grading hf hg
  obtain ⟨M, hm⟩ := (full f g).extend_grading L
  exact ⟨M, hl.comp hm, hr.comp hm⟩

variable {k : Type*} [Field k] [Algebra k A]

/-- The two amalgams used at lines 748 and 752 exist. The copy on the
right is entirely even. The common subring need only contain the scalars
and be even on the left. -/
theorem even_joint (f : K →+* A) (g : K →+* B) (hf : ∀ a, G.Even (f a))
    (hk : ∀ c : k, ∃ t : K, f t = algebraMap k A c ∧ ∀ z, g t * z = z * g t) :
    EvenJoint k G f g := by
  have h₁ : (Grading.trivial K).Preserves G f :=
    fun a => (hf a).trans (map_zero f).symm
  have h₂ : (Grading.trivial K).Preserves (Grading.trivial B) g :=
    fun _ => (map_zero g).symm
  obtain ⟨L, hl, hr⟩ := graded_fractions h₁ h₂
  refine ⟨_, inferInstance, L, inLeft f g, inRight f g, ?_, hl, ?_, RingHom.ext (agree f g)⟩
  · intro c y
    obtain ⟨t, ht, ht'⟩ := hk c
    rw [← ht]
    exact central f g t (fun _ => by rw [ht]; exact Algebra.commutes _ _) ht' _
  · exact fun a => hr.even (show (Grading.trivial B).Even a from rfl)

end Amalgam

/-- All conclusions of `prop:limit`(d) from graded EC of B, its even
subring inclusion and a nonzero odd element. Both amalgamations have
been constructed. -/
theorem GradedEC.limit_of_even {E B k : Type*} [DivisionRing E] [DivisionRing B]
    [Field k] [Algebra k E] [Algebra k B] [Countable B] {G : Grading B} (h : GradedEC k G)
    (i : E →+* B) (hi : i.fieldRange = G.even) (hk : ∀ a : k, i (algebraMap k E a) = algebraMap k B a)
    {s : B} (hs : G.Odd s) (hn : s ≠ 0) :
    EC k E ∧ EC k B ∧ RingElementary i ∧
      ∃ e : E ≃+* B, ∀ a : k, e (algebraMap k E a) = algebraMap k B a := by
  have he (a) : G.Even (i a) := G.mem_even.mp (hi ▸ i.mem_fieldRange_self a)
  apply h.limit i hi hk hs hn
  · intro U _ j hj
    exact Amalgam.even_joint i j he (fun c => ⟨_, hk c, hj c⟩)
  · exact Amalgam.even_joint i i he
      (fun c => ⟨_, hk c, fun y => by rw [hk]; exact Algebra.commutes _ _⟩)

end FreeCenter
