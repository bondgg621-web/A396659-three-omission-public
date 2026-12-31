import FixedCollisionCounting
import Degrees
import Mathlib.Data.Finset.Powerset
set_option warningAsError true
namespace A396659Counting
open A396659Trail

def absent (n : Nat) (S : Finset Arc) : List Arc := (complete n).filter fun e => decide (e∈S)
def retained (n : Nat) (S : Finset Arc) : List Arc := (complete n).filter fun e => decide (e∉S)

def MissingState (n : Nat) := {p : Finset Arc × Fin n // p.1 ⊆ (complete n).toFinset ∧ p.1.card=3 ∧ flow (retained n p.1) 0 p.2.val}

noncomputable instance missingFintype (n : Nat) : Fintype (MissingState n) := by
  classical
  apply Fintype.ofFinset (((complete n).toFinset.powerset ×ˢ (Finset.univ : Finset (Fin n))).filter fun p => p.1.card=3 ∧ flow (retained n p.1) 0 p.2.val)
  intro p
  change p ∈ _ ↔ p.1 ⊆ (complete n).toFinset ∧ p.1.card=3 ∧ flow (retained n p.1) 0 p.2.val
  simp

theorem mem_absent (n : Nat) (S : Finset Arc) (e : Arc) : e∈absent n S ↔ e∈complete n ∧ e∈S := by
  simp [absent,List.mem_filter]

theorem mem_retained (n : Nat) (S : Finset Arc) (e : Arc) : e∈retained n S ↔ e∈complete n ∧ e∉S := by
  simp [retained,List.mem_filter]

theorem absent_card (n : Nat) (S : Finset Arc) (h : S ⊆ (complete n).toFinset) : (absent n S).length=S.card := by
  have H : (absent n S).toFinset=S := by
    ext e
    simp [mem_absent]
    exact fun he => List.mem_toFinset.mp (h he)
  have hn : (absent n S).Nodup := List.filter_sublist.nodup (complete_nodup n)
  rw [← List.toFinset_card_of_nodup hn,H]

theorem complement_perm (n : Nat) (S : Finset Arc) : (complete n).Perm (retained n S++absent n S) := by
  have h := (List.filter_append_perm (fun e => decide (e∈S)) (complete n)).symm
  have he : (complete n).filter (fun e => !decide (e∈S))=retained n S := by
    congr
    funext e
    by_cases h : e∈S <;> simp [h]
  rw [he] at h
  exact h.trans List.perm_append_comm

theorem retained_len (n : Nat) (S : Finset Arc) (h : S ⊆ (complete n).toFinset) (hc : S.card=3) :
    (retained n S).length=n*n-3 := by
  have H := (complement_perm n S).length_eq
  rw [length_complete,List.length_append,absent_card n S h,hc] at H
  omega

theorem retained_nodup (n : Nat) (S : Finset Arc) : (retained n S).Nodup := List.filter_sublist.nodup (complete_nodup n)

theorem state_missing_bal (n : Nat) (M : MissingState n) : A396659General.admissible (absent n M.val.1) M.val.2.val := by
  have hp := complement_perm n M.val.1
  have hOut v : outD (complete n) v=outD (retained n M.val.1) v+outD (absent n M.val.1) v := by
    simpa [outD,List.map_append,List.count_append] using (hp.map Prod.fst).count_eq v
  have hIn v : inD (complete n) v=inD (retained n M.val.1) v+inD (absent n M.val.1) v := by
    simpa [inD,List.map_append,List.count_append] using (hp.map Prod.snd).count_eq v
  exact residual_flow _ _ _ 0 0 M.val.2.val (complete_balance n) M.property.2.2 hOut hIn

theorem state_positive (n : Nat) (hn : 3≤n) (M : MissingState n) (v : Fin n) : 0<outD (retained n M.val.1) v.val := by
  apply retained_positive n (absent n M.val.1) _ M.val.2.val v.val hn v.isLt
  · rw [absent_card n M.val.1 M.property.1,M.property.2.1]
  · exact List.filter_sublist.nodup (complete_nodup n)
  · exact state_missing_bal n M
  · exact complement_perm n M.val.1

def start (n : Nat) (hn : 3≤n) : Fin n := ⟨0,by omega⟩
def allFixed (n : Nat) (hn : 3≤n) : Type := Σ M : MissingState n, FixedCollision (retained n M.val.1) (start n hn) M.val.2

def Literal (n : Nat) := {W : List Arc // W∈collisionWalks n (n*n-2)}
instance literalFintype (n : Nat) : Fintype (Literal n) := Fintype.ofFinset (collisionWalks n (n*n-2)).toFinset (by intro W; change W∈(collisionWalks n (n*n-2)).toFinset ↔ W∈collisionWalks n (n*n-2); simp)

theorem literal_card (n : Nat) : Fintype.card (Literal n)=T n (n*n-2) := by
  have H : Fintype.card (Literal n) = (collisionWalks n (n*n-2)).toFinset.card := Fintype.card_ofFinset _ (by intro W; change W∈(collisionWalks n (n*n-2)).toFinset ↔ W∈collisionWalks n (n*n-2); simp)
  rw [H,List.toFinset_card_of_nodup (collisionWalks_nodup _ _)]; rfl

def forgetMissing (n : Nat) (hn : 3≤n) (X : allFixed n hn) : Literal n := by
  refine ⟨X.2.val,?_⟩
  apply (collisionWalks_exact _ _ _).mpr
  obtain ⟨U,w,hwalk,hperm,hrep,hW⟩ := X.2.property
  have hlen := hperm.length_eq
  rw [retained_len n X.1.val.1 X.1.property.1 X.1.property.2.1] at hlen
  have hnd := hperm.nodup_iff.mp (retained_nodup n X.1.val.1)
  have hComplete : ∀ e∈U,e∈complete n := fun e he => (mem_retained _ _ _).mp (hperm.mem_iff.mpr he) |>.1
  have hU : validPrefix n (n*n-2-1) 0 [] U := ⟨by omega,hnd,fun e he => ⟨((mem_complete n e).mp (hComplete e he)).2,by simp⟩,X.1.val.2.val,hwalk⟩
  have hcover : ∀ a b, a<n → b<n → (a,b)∈U ∨ (a,b)∈absent n X.1.val.1 := by
    intro a b ha hb
    have h := (mem_complete n (a,b)).mpr ⟨ha,hb⟩
    by_cases hs : (a,b)∈X.1.val.1
    · exact Or.inr ((mem_absent _ _ _).mpr ⟨h,hs⟩)
    · exact Or.inl (hperm.mem_iff.mp ((mem_retained _ _ _).mpr ⟨h,hs⟩))
  have hMissingLen : (absent n X.1.val.1).length=3 := by rw [absent_card n X.1.val.1 X.1.property.1,X.1.property.2.1]
  have hnn : 3≤n*n := le_trans hn (Nat.le_mul_of_pos_left n (by omega))
  exact ⟨by omega,U,X.1.val.2.val,w,hW,hU,hwalk,hrep,fun v hv => Or.inr (three_missing_all_visited n v hn hv U _ hMissingLen hcover)⟩

theorem forgetMissing_injective (n : Nat) (hn : 3≤n) : Function.Injective (forgetMissing n hn) := by
  intro ⟨M,X⟩ ⟨N,Y⟩ he
  have heW : X.val=Y.val := congrArg Subtype.val he
  obtain ⟨U,w,hU,hpermU,hrU,hW⟩ := X.property
  obtain ⟨V,z,hV,hpermV,hrV,hY⟩ := Y.property
  rw [hW,hY] at heW
  have ⟨hUV,he⟩ := last_split_unique U V _ _ heW
  have ht : M.val.2=N.val.2 := Fin.ext (congrArg Prod.fst he)
  have hS : M.val.1=N.val.1 := by
    ext e
    constructor
    · intro hm
      by_contra hN
      have hc := List.mem_toFinset.mp (M.property.1 hm)
      have hV := hpermV.mem_iff.mp ((mem_retained _ _ _).mpr ⟨hc,hN⟩)
      have hU := hpermU.mem_iff.mpr (hUV ▸ hV)
      exact ((mem_retained _ _ _).mp hU).2 hm
    · intro hN
      by_contra hm
      have hc := List.mem_toFinset.mp (N.property.1 hN)
      have hU := hpermU.mem_iff.mp ((mem_retained _ _ _).mpr ⟨hc,hm⟩)
      have hV := hpermV.mem_iff.mpr (hUV ▸ hU)
      exact ((mem_retained _ _ _).mp hV).2 hN
  have hMN : M=N := Subtype.ext (Prod.ext hS ht)
  subst N
  have hXY : X=Y := Subtype.ext (hW.trans (heW.trans hY.symm))
  subst Y; rfl

theorem forgetMissing_surjective (n : Nat) (hn : 3≤n) : Function.Surjective (forgetMissing n hn) := by
  intro W
  have H := (collisionWalks_exact n (n*n-2) W.val).mp W.property
  obtain ⟨_,U,t,w,hW,hvalid,hwalk,hrepeat,hvisit⟩ := H
  have hV : validPrefix n (n*n-3) 0 [] U := by simpa [Nat.sub_sub] using hvalid
  obtain ⟨hr,hnd,hperm,t',hw',hbal,hcat⟩ := prefix_missing_catalog n hn U hV
  let S := (missing n U).toFinset
  have hsub : S⊆(complete n).toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp he)).1
  have hcard : S.card=3 := by rw [List.toFinset_card_of_nodup hnd,hr]
  have ht : t<n := walk_tails_bound hwalk n (by omega) (fun e he => (hV.2.2.1 e he).1) (t,w) hrepeat
  have hUV : (retained n S).Perm U := by
    apply perm_nodup_same _ _ (retained_nodup n S) hV.2.1
    intro e
    constructor
    · intro he
      obtain ⟨hc,hs⟩ := (mem_retained _ _ _).mp he
      by_contra hU
      apply hs
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc,by simp [hU]⟩)
    · intro he
      apply (mem_retained _ _ _).mpr
      constructor
      · exact (mem_complete n e).mpr ⟨walk_tails_bound hwalk n (by omega) (fun e he => (hV.2.2.1 e he).1) e he,(hV.2.2.1 e he).1⟩
      · intro hs
        have H := (List.mem_filter.mp (List.mem_toFinset.mp hs)).2
        simp [he] at H
  have hf : flow (retained n S) 0 t := by
    intro v
    have hOut : outD (retained n S) v=outD U v := (hUV.map Prod.fst).count_eq v
    have hIn : inD (retained n S) v=inD U v := (hUV.map Prod.snd).count_eq v
    rw [hOut,hIn]
    exact walk_flow hwalk v
  let M : MissingState n := ⟨(S,⟨t,ht⟩),hsub,hcard,hf⟩
  refine ⟨⟨M,⟨W.val,U,w,hwalk,hUV,hrepeat,hW⟩⟩,?_⟩
  rfl

noncomputable def missingEquiv (n : Nat) (hn : 3≤n) : allFixed n hn ≃ Literal n :=
  Equiv.ofBijective _ ⟨forgetMissing_injective n hn,forgetMissing_surjective n hn⟩

noncomputable instance allFixedFintype (n : Nat) (hn : 3≤n) : Fintype (allFixed n hn) :=
  inferInstanceAs (Fintype (Σ M : MissingState n, FixedCollision (retained n M.val.1) (start n hn) M.val.2))

theorem collision_count_by_missing_trees (n : Nat) (hn : 3≤n) : T n (n*n-2) =
    ∑ M : MissingState n, Fintype.card (TreeFor (retained n M.val.1) M.val.2) *
    (∏ v : Fin n, if v=M.val.2 then (outD (retained n M.val.1) v.val).factorial else
      (outD (retained n M.val.1) v.val-1).factorial) * outD (retained n M.val.1) M.val.2.val := by
  rw [← literal_card, ← Fintype.card_congr (missingEquiv n hn)]
  change Fintype.card (Σ M : MissingState n, FixedCollision (retained n M.val.1) (start n hn) M.val.2) = _
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro M hm
  apply fixedCollision_card _ _ _ (retained_nodup _ _)
  · intro e he
    exact ((mem_complete n e).mp ((mem_retained n M.val.1 e).mp he).1).2
  · intro e he
    exact ((mem_complete n e).mp ((mem_retained n M.val.1 e).mp he).1).1
  · exact state_positive n hn M
  · exact M.property.2.2

#print axioms collision_count_by_missing_trees
#print axioms state_positive
#print axioms forgetMissing
end A396659Counting
