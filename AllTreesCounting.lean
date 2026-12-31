import TrailCounting
set_option warningAsError true
namespace A396659Counting
open A396659Trail

abbrev TreeFor {n : Nat} (F : List Arc) (t : Fin n) := {P : Fin n → Fin n //
    P t=t ∧ (∀ v : Fin n, v≠t → (P v).val ∈ outgoing F v.val) ∧
    ∀ v : Fin n, ParentPath (pNat t (fun (v : Fin n) => (P v).val)) t.val v.val}

noncomputable instance treeFintype {n : Nat} (F : List Arc) (t : Fin n) : Fintype (TreeFor F t) := Fintype.ofFinite _

def Euler {n : Nat} (F : List Arc) (s t : Fin n) := {U : List Arc // Walk s.val U t.val ∧ F.Perm U}
noncomputable instance eulerFintype {n : Nat} (F : List Arc) (s t : Fin n) : Fintype (Euler F s t) := by
  classical
  apply Fintype.ofFinset (F.permutations.toFinset.filter (fun U => Walk s.val U t.val))
  intro U
  change U∈F.permutations.toFinset.filter _ ↔ Walk s.val U t.val ∧ F.Perm U
  simp only [Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
  exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩

theorem parent_exists {n : Nat} (U : List Arc) (hBound : ∀ e∈U,e.2<n) (v : Nat)
    (hp : 0<outD U v) : ∃ w, w<n ∧ parentOf U v=some w := by
  unfold parentOf
  cases H : (outgoing U v).getLast? with
  | none =>
    have hh := List.getLast?_eq_none_iff.mp H
    rw [← outgoing_length,hh] at hp
    simp at hp
  | some w =>
    obtain ⟨pre,hpre⟩ := List.getLast?_eq_some_iff.mp H
    have hmem : w∈outgoing U v := by rw [hpre]; simp
    exact ⟨w,hBound _ ((repeat_choices U v w).mp hmem),rfl⟩

theorem euler_bound {n : Nat} (F : List Arc) (s t : Fin n) (hb : ∀ e∈F,e.2<n) (U : Euler F s t) : ∀ e∈U.val,e.2<n :=
  fun e he => hb e (U.property.2.mem_iff.mpr he)

theorem euler_pos {n : Nat} (F : List Arc) (s t : Fin n) (hpos : ∀ v : Fin n, 0<outD F v.val) (U : Euler F s t) : ∀ v : Fin n, 0<outD U.val v.val := by
  intro v
  have H := (U.property.2.map Prod.fst).count_eq v.val
  change outD F v.val = outD U.val v.val at H
  rw [← H]; exact hpos v

def parentExtract {n : Nat} (F : List Arc) (s t : Fin n) (hb : ∀ e∈F,e.2<n) (hpos : ∀ v : Fin n, 0<outD F v.val)
    (U : Euler F s t) (v : Fin n) : Fin n :=
  if v=t then t else ⟨(parentOf U.val v.val).getD t.val, by
    obtain ⟨w,hw,he⟩ := parent_exists U.val (euler_bound F s t hb U) v.val (euler_pos F s t hpos U v)
    simp [he,hw]⟩

theorem parentExtract_eq {n : Nat} (F : List Arc) (s t : Fin n) (hb : ∀ e∈F,e.2<n) (hpos : ∀ v : Fin n, 0<outD F v.val)
    (U : Euler F s t) (v : Fin n) (hv : v≠t) : parentOf U.val v.val=some ((parentExtract F s t hb hpos U v).val) := by
  unfold parentExtract
  rw [if_neg hv]
  obtain ⟨w,hw,he⟩ := parent_exists U.val (euler_bound F s t hb U) v.val (euler_pos F s t hpos U v)
  simp [he]

theorem path_transfer_before_root (P Q : Nat → Option Nat) (t : Nat)
    (h : ∀ v w, v≠t → P v=some w → Q v=some w) {v : Nat} (hp : ParentPath P t v) : ParentPath Q t v := by
  induction hp with
  | done => exact ParentPath.done
  | @step v w he p ih =>
    by_cases hv : v=t
    · subst v; exact ParentPath.done
    · exact ParentPath.step (h _ _ hv he) ih

theorem parentExtract_tree {n : Nat} (F : List Arc) (s t : Fin n) (hb : ∀ e∈F,e.2<n) (htail : ∀ e∈F,e.1<n)
    (hpos : ∀ v : Fin n, 0<outD F v.val) (U : Euler F s t) :
    let P := parentExtract F s t hb hpos U
    P t=t ∧ (∀ v : Fin n, v≠t → (P v).val ∈ outgoing F v.val) ∧ ∀ v : Fin n, ParentPath (pNat t (fun (v : Fin n) => (P v).val)) t.val v.val := by
  dsimp only
  refine ⟨by simp [parentExtract],?_,?_⟩
  · intro v hv
    have h := parentExtract_eq F s t hb hpos U v hv
    unfold parentOf at h
    obtain ⟨pre,hpre⟩ := List.getLast?_eq_some_iff.mp h
    have hm : (parentExtract F s t hb hpos U v).val∈outgoing U.val v.val := by rw [hpre]; simp
    exact (outgoing_of_perm U.property.2 v.val).mem_iff.mpr hm
  · intro v
    apply path_transfer_before_root (parentOf U.val) _ t.val _ (trail_parent_reach U.property.1 v.val (euler_pos F s t hpos U v))
    intro x w hx he
    have hxn : x<n := by
      unfold parentOf at he
      obtain ⟨pre,hpre⟩ := List.getLast?_eq_some_iff.mp he
      have hm : w∈outgoing U.val x := by rw [hpre]; simp
      have hmem := (repeat_choices U.val x w).mp hm
      exact htail _ (U.property.2.mem_iff.mpr hmem)
    unfold pNat
    rw [dif_pos hxn,if_neg hx]
    have H := parentExtract_eq F s t hb hpos U ⟨x,hxn⟩ (fun h => hx (congrArg Fin.val h))
    rw [he] at H
    exact H.symm

def treeOf {n : Nat} (F : List Arc) (s t : Fin n) (hb : ∀ e∈F,e.2<n) (htail : ∀ e∈F,e.1<n)
    (hpos : ∀ v : Fin n, 0<outD F v.val) (U : Euler F s t) : TreeFor F t :=
  ⟨parentExtract F s t hb hpos U,parentExtract_tree F s t hb htail hpos U⟩

def allTreeTrails {n : Nat} (F : List Arc) (s t : Fin n) : Type :=
  Σ P : TreeFor F t, TrailFor F s t (fun v => (P.val v).val)

def forgetTree {n : Nat} (F : List Arc) (s t : Fin n) (X : allTreeTrails F s t) : Euler F s t :=
  ⟨X.2.val,X.2.property.1,X.2.property.2.1⟩

theorem forgetTree_injective {n : Nat} (F : List Arc) (s t : Fin n) : Function.Injective (forgetTree F s t) := by
  intro ⟨P,U⟩ ⟨Q,V⟩ he
  have hUV : U.val=V.val := congrArg Subtype.val he
  have hPQ : P=Q := by
    apply Subtype.ext
    funext v
    by_cases hv : v=t
    · subst v; exact P.property.1.trans Q.property.1.symm
    · apply Fin.ext
      have hp := U.property.2.2 v hv
      have hq := V.property.2.2 v hv
      rw [hUV] at hp
      exact Option.some.inj (hp.symm.trans hq)
  subst Q
  have he' : U=V := Subtype.ext hUV
  subst V; rfl

theorem forgetTree_surjective {n : Nat} (F : List Arc) (s t : Fin n) (hb : ∀ e∈F,e.2<n) (htail : ∀ e∈F,e.1<n)
    (hpos : ∀ v : Fin n, 0<outD F v.val) : Function.Surjective (forgetTree F s t) := by
  intro U
  refine ⟨⟨treeOf F s t hb htail hpos U,⟨U.val,U.property.1,U.property.2,?_⟩⟩,rfl⟩
  intro v hv
  exact parentExtract_eq F s t hb hpos U v hv

noncomputable def allTreeEquiv {n : Nat} (F : List Arc) (s t : Fin n) (hb : ∀ e∈F,e.2<n) (htail : ∀ e∈F,e.1<n)
    (hpos : ∀ v : Fin n, 0<outD F v.val) : allTreeTrails F s t ≃ Euler F s t :=
  Equiv.ofBijective _ ⟨forgetTree_injective F s t,forgetTree_surjective F s t hb htail hpos⟩

theorem euler_count_by_trees {n : Nat} (F : List Arc) (s t : Fin n) (hn : F.Nodup)
    (hb : ∀ e∈F,e.2<n) (htail : ∀ e∈F,e.1<n) (hpos : ∀ v : Fin n, 0<outD F v.val)
    (hf : flow F s.val t.val) : Fintype.card (Euler F s t) = Fintype.card (TreeFor F t) *
      ∏ v : Fin n, if v=t then (outD F v.val).factorial else (outD F v.val-1).factorial := by
  letI ft (P : TreeFor F t) := trailFintype F s t (fun v => (P.val v).val) hn P.property.2.1 htail hf P.property.2.2
  letI : Fintype (allTreeTrails F s t) := inferInstanceAs (Fintype (Σ P : TreeFor F t, TrailFor F s t (fun v => (P.val v).val)))
  rw [← Fintype.card_congr (allTreeEquiv F s t hb htail hpos)]
  change Fintype.card (Σ P : TreeFor F t, TrailFor F s t (fun v => (P.val v).val)) = _
  rw [Fintype.card_sigma]
  rw [Finset.sum_congr rfl (fun P _ => fixed_tree_trail_count F s t (fun v => (P.val v).val) hn P.property.2.1 htail hf P.property.2.2)]
  simp [Finset.sum_const,Nat.nsmul_eq_mul]

#print axioms euler_count_by_trees
end A396659Counting
