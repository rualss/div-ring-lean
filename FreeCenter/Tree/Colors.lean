module

public import FreeCenter.Tree.Cosets

/-! A two-color separation argument for the amalgam tree of
`base:free-tree`. A prescribed edge parity on the coset graph
is realized by differences of vertex colors. The proof uses the
universal property of the amalgam on permutations of two copies
of the group. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace CosetTree

open SimpleGraph

variable {G : Type u} [Group G] (A B : Subgroup G)


def Splits := ∀ f g : G →* Equiv.Perm (G × Bool), (∀ x ∈ A ⊓ B, f x = g x) →
  ∃ h : G →* Equiv.Perm (G × Bool), (∀ x ∈ A, h x = f x) ∧ (∀ x ∈ B, h x = g x)

variable {A B}

def motion (d : G → Bool) : G →* Equiv.Perm (G × Bool) where
  toFun g :=
    { toFun := fun p => (p.1*g⁻¹,(p.2 ^^ d p.1) ^^ d (p.1*g⁻¹))
      invFun := fun p => (p.1*g,(p.2 ^^ d p.1) ^^ d (p.1*g))
      left_inv := by
        rintro ⟨x,b⟩
        simp
      right_inv := by
        rintro ⟨x,b⟩
        simp }
  map_one' := by
    ext ⟨x,b⟩ <;> simp
  map_mul' := by
    intro x y
    apply Equiv.ext
    rintro ⟨a,b⟩
    simp [Equiv.Perm.mul_apply,mul_assoc]

theorem motion_inv (d : G → Bool) (x g : G) (b : Bool) :
    motion d g⁻¹ (x,b) = (x*g,(b ^^ d x) ^^ d (x*g)) := by
  change (x* (g⁻¹)⁻¹,_) = _
  rw [inv_inv]

theorem first_coord (hg : Generate A B) (h : G →* Equiv.Perm (G × Bool))
    (hf : ∀ x ∈ A, h x = motion (fun _ => false) x)
    {d : G → Bool} (hd : ∀ x ∈ B, h x = motion d x) (g : G) (p : G × Bool) :
    (h g p).1 = p.1*g⁻¹ := by
  let K : Subgroup G :=
    { carrier := {g | ∀ q : G × Bool, (h g q).1 = q.1*g⁻¹}
      one_mem' := fun q => by simp
      mul_mem' := fun {x y} hx hy q => by
        rw [map_mul,Equiv.Perm.mul_apply,hx,hy,mul_inv_rev,mul_assoc]
      inv_mem' := by
        intro x hx q
        have := hx (h x⁻¹ q)
        rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one,Equiv.Perm.one_apply] at this
        exact by rw [inv_inv]; exact mul_inv_eq_iff_eq_mul.mp this.symm }
  have hk : K = ⊤ := hg K (fun x hx q => by rw [hf _ hx]; rfl)
    (fun x hx q => by rw [hd _ hx]; rfl)
  exact (show g ∈ K from hk.symm ▸ Subgroup.mem_top _) p

theorem descend (A : Subgroup G) (c : G → Bool) (h : ∀ x g, g ∈ A → c (x*g) = c x) :
    ∃ t : G ⧸ A → Bool, ∀ x : G, t (QuotientGroup.mk x) = c x := by
  have he (x y : G) (he : QuotientGroup.leftRel A x y) : c x = c y := by
    have := h x _ (QuotientGroup.leftRel_apply.mp he)
    rwa [mul_inv_cancel_left,eq_comm] at this
  exact ⟨Quotient.lift c he,fun _ => rfl⟩

theorem colors (hg : Generate A B) (hs : Splits A B) (d : G → Bool)
    (hd : ∀ x g, g ∈ A ⊓ B → d (x*g) = d x) :
    ∃ c : Vertex A B → Bool, ∀ x, c (right A B x) = (c (left A B x) ^^ d x) := by
  have he (g) (h : g ∈ A ⊓ B) :
      motion (fun _ => false) g = motion d g := by
    apply Equiv.ext
    rintro ⟨x,b⟩
    change (x*g⁻¹,(b ^^ false) ^^ false) = (x*g⁻¹,(b ^^ d x) ^^ d (x*g⁻¹))
    simp [hd _ _ (inv_mem h)]
  obtain ⟨f,hf,hf'⟩ := hs _ _ he
  let l (x : G) := (f x⁻¹ (1,false)).2
  have hp (x : G) : f x⁻¹ (1,false) = (x,l x) := Prod.ext
    (by rw [first_coord hg f hf hf',inv_inv,one_mul]) rfl
  have hl (x g) (ha : g ∈ A) : l (x*g) = l x := by
    change (f _ _).2 = _
    rw [mul_inv_rev,map_mul,Equiv.Perm.mul_apply,hp,hf _ (inv_mem ha),motion_inv]
    simp
  have hr (x g) (hb : g ∈ B) : (l (x*g) ^^ d (x*g)) = (l x ^^ d x) := by
    unfold l
    rw [mul_inv_rev,map_mul,Equiv.Perm.mul_apply,hp,hf' _ (inv_mem hb),motion_inv]
    simp [l]
  obtain ⟨a,ha⟩ := descend A l hl
  obtain ⟨b,hb⟩ := descend B (fun g => l g ^^ d g) hr
  exact ⟨Sum.elim a b,fun x => by simp [right,left,hb,ha]⟩


open scoped Classical

theorem bridge (hg : Generate A B) (hs : Splits A B) (g : G) :
    (graph A B).IsBridge s(left A B g,right A B g) := by
  let e (x : G) := s(left A B x,right A B x)
  let d (x : G) := decide (e x = e g)
  have hd (x y : G) (h : y ∈ A ⊓ B) : d (x*y) = d x := by
    simp only [d,e,left_mul _ _ _ h.1,right_mul _ _ _ h.2]
  obtain ⟨c,hc⟩ := colors hg hs d hd
  have he (x : G) (hn : e x ≠ e g) : c (right A B x) = c (left A B x) := by
    rw [hc,show d x = false from decide_eq_false hn,Bool.xor_false]
  have h (x y) (ha : ((graph A B).deleteEdges {e g}).Adj x y) : c x = c y := by
    obtain ⟨⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩,hn⟩ := deleteEdges_adj.mp ha
    · exact (he a hn).symm
    rw [Sym2.eq_swap] at hn
    exact he a hn
  apply isBridge_iff.mpr
  rintro ⟨p⟩
  have hh := Tree.constant_on_walk c h p
  rw [hc,show d g = true from decide_eq_true rfl,Bool.xor_true] at hh
  cases hd : c (left A B g) <;> simp [hd] at hh

theorem tree (hg : Generate A B) (hs : Splits A B) : (graph A B).IsTree := by
  refine ⟨connected hg,isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  rintro x y ⟨g,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact bridge hg hs g
  rw [Sym2.eq_swap]
  exact bridge hg hs g

end CosetTree
end
end FreeCenter
