import FactorialWeight
set_option warningAsError true
namespace A396659Counting
open A396659General

def Pattern (S : Finset Nat) := {p : Finset Arc × Nat //
    p.1.card=3 ∧
    (∀ e∈p.1, e.1∈insert 0 S ∧ e.2∈insert 0 S) ∧
    (∀ v∈S, ∃ e∈p.1, e.1=v ∨ e.2=v) ∧
    p.2∈insert 0 S ∧ admissible p.1.toList p.2}

theorem perm_admissible {A B : Shape} (h : A.Perm B) (t : Nat) :
    admissible A t ↔ admissible B t := by
  have ho (v : Nat) : outD A v=outD B v := (h.map Prod.fst).count_eq v
  have hi (v : Nat) : inD A v=inD B v := (h.map Prod.snd).count_eq v
  unfold admissible
  simp_rw [ho,hi]

theorem image_arc_perm (A : Finset Arc) (f : Nat → Nat) (P : Nat → Prop)
    (hf : ∀ a b, P a → P b → f a=f b → a=b)
    (hA : ∀ e∈A, P e.1 ∧ P e.2) :
    (A.image (mapArc f)).toList.Perm (A.toList.map (mapArc f)) := by
  apply A396659Trail.perm_nodup_same _ _ (Finset.nodup_toList _) (relabel_nodup _ f P hf
    (fun e he => hA e (Finset.mem_toList.mp he)) (Finset.nodup_toList _))
  intro e
  simp [Finset.mem_image,List.mem_map]

theorem Pattern.ext' {S : Finset Nat} {a b : Pattern S} (h1 : a.val.1=b.val.1) (h2 : a.val.2=b.val.2) : a=b :=
  Subtype.ext (Prod.ext h1 h2)

def mapPattern (S T : Finset Nat) (f : Nat → Nat)
    (hf : ∀ a b, a∈insert 0 S → b∈insert 0 S → f a=f b → a=b)
    (h0 : f 0=0) (hmap : ∀ a∈S, f a∈T) (hsurj : ∀ b∈T, ∃ a∈S, f a=b)
    (P : Pattern S) : Pattern T := by
  refine ⟨(P.val.1.image (mapArc f),f P.val.2),?_,?_,?_,?_,?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact P.property.1
    · intro a ha b hb h
      exact Prod.ext (hf _ _ (P.property.2.1 a ha).1 (P.property.2.1 b hb).1 (congrArg Prod.fst h))
        (hf _ _ (P.property.2.1 a ha).2 (P.property.2.1 b hb).2 (congrArg Prod.snd h))
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    have hh := P.property.2.1 a ha
    have H (u : Nat) (hu : u∈insert 0 S) : f u∈insert 0 T := by
      rcases Finset.mem_insert.mp hu with rfl|hu
      · simp [h0]
      · exact Finset.mem_insert_of_mem (hmap u hu)
    exact ⟨H _ hh.1,H _ hh.2⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := hsurj b hb
    obtain ⟨e,he,hv⟩ := P.property.2.2.1 a ha
    exact ⟨mapArc f e,Finset.mem_image.mpr ⟨e,he,rfl⟩,hv.elim (fun h => Or.inl (congrArg f h)) (fun h => Or.inr (congrArg f h))⟩
  · rcases Finset.mem_insert.mp P.property.2.2.2.1 with h|h
    · simp [h,h0]
    · exact Finset.mem_insert_of_mem (hmap _ h)
  · have h := relabel_admissible P.val.1.toList P.val.2 f (fun v => v∈insert 0 S) hf
        (fun e he => P.property.2.1 e (Finset.mem_toList.mp he)) (by simp)
        P.property.2.2.2.1 h0 P.property.2.2.2.2
    exact (perm_admissible (image_arc_perm P.val.1 f _ hf P.property.2.1) _).mpr h

theorem mapPattern_inverse (S T : Finset Nat) (f g : Nat → Nat)
    (hf : ∀ a b, a∈insert 0 S → b∈insert 0 S → f a=f b → a=b)
    (hg : ∀ a b, a∈insert 0 T → b∈insert 0 T → g a=g b → a=b)
    (hf0 : f 0=0) (hg0 : g 0=0)
    (hmap : ∀ a∈S, f a∈T) (hmap' : ∀ a∈T, g a∈S)
    (hsurj : ∀ b∈T, ∃ a∈S, f a=b) (hsurj' : ∀ b∈S, ∃ a∈T, g a=b)
    (hgf : ∀ a∈insert 0 S, g (f a)=a) (P : Pattern S) :
    mapPattern T S g hg hg0 hmap' hsurj' (mapPattern S T f hf hf0 hmap hsurj P)=P := by
  apply Pattern.ext'
  · change (P.val.1.image (mapArc f)).image (mapArc g)=P.val.1
    rw [Finset.image_image]
    calc
      _ = P.val.1.image id := by
        apply Finset.image_congr
        intro e he
        have h := P.property.2.1 e he
        exact Prod.ext (hgf _ h.1) (hgf _ h.2)
      _ = _ := Finset.image_id
  · exact hgf _ P.property.2.2.2.1
def extendByZero {S T : Finset Nat} (e : {x // x∈S} ≃ {x // x∈T}) (v : Nat) : Nat :=
  if h : v∈S then (e ⟨v,h⟩).val else 0

theorem extend_zero {S T : Finset Nat} (e : {x // x∈S} ≃ {x // x∈T}) (h0 : 0∉S) :
    extendByZero e 0=0 := by simp [extendByZero,h0]

theorem extend_map {S T : Finset Nat} (e : {x // x∈S} ≃ {x // x∈T}) (v : Nat) (h : v∈S) :
    extendByZero e v∈T := by simp [extendByZero,h,(e ⟨v,h⟩).property]

theorem extend_inverse {S T : Finset Nat} (e : {x // x∈S} ≃ {x // x∈T})
    (h0 : 0∉S) (h0' : 0∉T) (v : Nat) (hv : v∈insert 0 S) :
    extendByZero e.symm (extendByZero e v)=v := by
  rcases Finset.mem_insert.mp hv with rfl|hv
  · simp [extend_zero e h0,extend_zero e.symm h0']
  · have ht := (e ⟨v,hv⟩).property
    unfold extendByZero
    rw [dif_pos hv,dif_pos ht]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨v,hv⟩)

theorem extend_inj {S T : Finset Nat} (e : {x // x∈S} ≃ {x // x∈T})
    (h0 : 0∉S) (h0' : 0∉T) (a b : Nat) (ha : a∈insert 0 S) (hb : b∈insert 0 S)
    (h : extendByZero e a=extendByZero e b) : a=b := by
  have H := congrArg (extendByZero e.symm) h
  rwa [extend_inverse e h0 h0' a ha,extend_inverse e h0 h0' b hb] at H

theorem extend_surj {S T : Finset Nat} (e : {x // x∈S} ≃ {x // x∈T})
    (v : Nat) (hv : v∈T) : ∃ a∈S, extendByZero e a=v := by
  let a := e.symm ⟨v,hv⟩
  refine ⟨a.val,a.property,?_⟩
  unfold extendByZero
  rw [dif_pos a.property]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)

def patternEquiv {S T : Finset Nat} (e : {x // x∈S} ≃ {x // x∈T}) (h0 : 0∉S) (h0' : 0∉T) : Pattern S ≃ Pattern T where
  toFun := mapPattern S T (extendByZero e) (extend_inj e h0 h0') (extend_zero e h0) (extend_map e) (extend_surj e)
  invFun := mapPattern T S (extendByZero e.symm) (extend_inj e.symm h0' h0) (extend_zero e.symm h0') (extend_map e.symm) (extend_surj e.symm)
  left_inv := mapPattern_inverse S T _ _ _ _ _ _ _ _ _ _ (extend_inverse e h0 h0')
  right_inv := mapPattern_inverse T S _ _ _ _ _ _ _ _ _ _ (extend_inverse e.symm h0' h0)

noncomputable def sameCardPatternEquiv {S T : Finset Nat} (h : S.card=T.card) (h0 : 0∉S) (h0' : 0∉T) :
    Pattern S ≃ Pattern T :=
  patternEquiv ((Finset.equivFinOfCardEq h).trans (Finset.equivFinOfCardEq (rfl : T.card=T.card)).symm) h0 h0'

#print axioms sameCardPatternEquiv
#print axioms mapPattern_inverse
end A396659Counting
