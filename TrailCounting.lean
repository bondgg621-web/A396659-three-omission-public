import QueueCounting
import Target
set_option warningAsError true
namespace A396659Counting
open A396659Trail

theorem outgoing_count (A : List Arc) (u v : Nat) : (outgoing A u).count v=A.count (u,v) := by
  induction A with
  | nil => rfl
  | cons e es ih =>
    rw [outgoing_cons]
    by_cases he : e.1=u
    · simp [he,List.count_cons,ih,Prod.ext_iff]
    · simp [he,List.count_cons,ih,Prod.ext_iff]

theorem perm_of_outgoing_perm (A B : List Arc) (h : ∀ v, (outgoing A v).Perm (outgoing B v)) : A.Perm B := by
  apply List.perm_iff_count.mpr
  intro e
  have H := (h e.1).count_eq e.2
  rw [outgoing_count,outgoing_count] at H
  have hc (L : List Arc) : @List.count Arc instBEqOfDecidableEq e L = @List.count Arc instBEqProd e L := by
    induction L with
    | nil => rfl
    | cons a L ih => simp only [List.count_cons,beq_iff_eq,ih]
  rw [hc,hc]
  simpa using H

theorem outgoing_of_perm {A B : List Arc} (h : A.Perm B) (v : Nat) : (outgoing A v).Perm (outgoing B v) :=
  h.filterMap _

def assembleList (L : List Nat) (Q : Nat → List Nat) : List Arc := L.flatMap fun u => (Q u).map fun w => (u,w)

theorem outgoing_single (V : List Nat) (u v : Nat) : outgoing (V.map fun w => (u,w)) v = if u=v then V else [] := by
  induction V with
  | nil => simp [outgoing]
  | cons a V ih =>
    simp only [List.map_cons,outgoing_cons,ih]
    by_cases he : u=v <;> simp [he]

theorem assemble_out (L : List Nat) (Q : Nat → List Nat) (v : Nat) (h : L.Nodup) :
    outgoing (assembleList L Q) v=if v∈L then Q v else [] := by
  induction L with
  | nil => simp [assembleList,outgoing]
  | cons a L ih =>
    obtain ⟨hnot,hL⟩ := List.nodup_cons.mp h
    simp only [assembleList,List.flatMap_cons,outgoing_append,outgoing_single]
    rw [← assembleList,ih hL]
    by_cases he : a=v
    · subst a; simp [hnot]
    · simp [he,Ne.symm he]

def QNat {n : Nat} {O : Fin n → List Nat} {t : Fin n} {P : Fin n → Nat}
    (Q : (v : Fin n) → QueueAt O t P v) (v : Nat) : List Nat := if h : v<n then (Q ⟨v,h⟩).1 else []

def pNat {n : Nat} (t : Fin n) (P : Fin n → Nat) (v : Nat) : Option Nat :=
  if h : v<n then if v=t.val then none else some (P ⟨v,h⟩) else none

def TrailFor {n : Nat} (F : List Arc) (s t : Fin n) (P : Fin n → Nat) :=
  {U : List Arc // Walk s.val U t.val ∧ F.Perm U ∧ ∀ v : Fin n, v≠t → parentOf U v.val=some (P v)}

def queuesOf {n : Nat} (F : List Arc) (s t : Fin n) (P : Fin n → Nat) (hn : F.Nodup)
    (hm : ∀ v : Fin n, v≠t → P v∈outgoing F v.val) (U : TrailFor F s t P) :
    (v : Fin n) → QueueAt (fun v => outgoing F v.val) t P v := fun v => by
  refine ⟨outgoing U.val v.val,?_⟩
  change outgoing U.val v.val ∈ options _ t P v
  unfold options
  have hp := (outgoing_of_perm U.property.2.1 v.val).symm
  by_cases hv : v=t
  · rw [if_pos hv]; exact List.mem_permutations.mpr hp
  · rw [if_neg hv]
    exact (fixedLast_exact _ _ _ (hm v hv) (outgoing_nodup F v.val hn)).mpr ⟨hp,U.property.2.2 v hv⟩

theorem queue_out_perm {n : Nat} (F : List Arc) (t : Fin n) (P : Fin n → Nat)
    (hn : F.Nodup) (hm : ∀ v : Fin n, v≠t → P v∈outgoing F v.val)
    (Q : (v : Fin n) → QueueAt (fun v => outgoing F v.val) t P v) (v : Fin n) :
    ((Q v).val).Perm (outgoing F v.val) := by
  by_cases hv : v=t
  · have h : (Q v).val ∈ (outgoing F v.val).permutations := by simpa [options,hv] using (Q v).property
    exact List.mem_permutations.mp h
  · have h : (Q v).val ∈ fixedLast (outgoing F v.val) (P v) := by simpa [options,hv] using (Q v).property
    exact ((fixedLast_exact _ _ _ (hm v hv) (outgoing_nodup F v.val hn)).mp h).1

theorem queue_last {n : Nat} (F : List Arc) (t : Fin n) (P : Fin n → Nat)
    (hn : F.Nodup) (hm : ∀ v : Fin n, v≠t → P v∈outgoing F v.val)
    (Q : (v : Fin n) → QueueAt (fun v => outgoing F v.val) t P v) (v : Fin n) (hv : v≠t) :
    (Q v).val.getLast?=some (P v) := by
  have h : (Q v).val ∈ fixedLast (outgoing F v.val) (P v) := by simpa [options,hv] using (Q v).property
  exact ((fixedLast_exact _ _ _ (hm v hv) (outgoing_nodup F v.val hn)).mp h).2

theorem outgoing_outside {n : Nat} (F : List Arc) (h : ∀ e∈F,e.1<n) (v : Nat) (hv : ¬v<n) : outgoing F v=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  exact hv (h (v,w) ((repeat_choices F v w).mp hw))

theorem assemble_perm {n : Nat} (F : List Arc) (t : Fin n) (P : Fin n → Nat)
    (hn : F.Nodup) (hm : ∀ v : Fin n, v≠t → P v∈outgoing F v.val)
    (hbound : ∀ e∈F,e.1<n)
    (Q : (v : Fin n) → QueueAt (fun v => outgoing F v.val) t P v) :
    (assembleList (List.range n) (QNat Q)).Perm F := by
  apply perm_of_outgoing_perm
  intro v
  rw [assemble_out _ _ _ List.nodup_range]
  by_cases hv : v<n
  · rw [if_pos (List.mem_range.mpr hv)]
    simp only [QNat,dif_pos hv]
    exact queue_out_perm F t P hn hm Q ⟨v,hv⟩
  · rw [if_neg (fun h => hv (List.mem_range.mp h)),outgoing_outside F hbound v hv]

theorem pNat_match {n : Nat} (F : List Arc) (t : Fin n) (P : Fin n → Nat)
    (hn : F.Nodup) (hm : ∀ v : Fin n, v≠t → P v∈outgoing F v.val)
    (Q : (v : Fin n) → QueueAt (fun v => outgoing F v.val) t P v)
    {v w : Nat} (h : pNat t P v=some w) : parentOf (assembleList (List.range n) (QNat Q)) v=some w := by
  unfold pNat at h
  by_cases hv : v<n
  · rw [dif_pos hv] at h
    by_cases ht : v=t.val
    · simp [ht] at h
    · simp only [if_neg ht,Option.some.injEq] at h
      unfold parentOf
      rw [assemble_out _ _ _ List.nodup_range,if_pos (List.mem_range.mpr hv)]
      simp only [QNat,dif_pos hv]
      have H := queue_last F t P hn hm Q ⟨v,hv⟩ (fun h => ht (congrArg Fin.val h))
      simpa [h] using H
  · simp [hv] at h

theorem parent_path_map (P Q : Nat → Option Nat) (t : Nat)
    (h : ∀ v w, P v=some w → Q v=some w) {v : Nat} (hp : ParentPath P t v) : ParentPath Q t v := by
  induction hp with
  | done => exact ParentPath.done
  | step he hpath ih => exact ParentPath.step (h _ _ he) ih

theorem queuesOf_injective {n : Nat} (F : List Arc) (s t : Fin n) (P : Fin n → Nat)
    (hn : F.Nodup) (hm : ∀ v : Fin n, v≠t → P v∈outgoing F v.val)
    (hbound : ∀ e∈F,e.1<n) : Function.Injective (queuesOf F s t P hn hm) := by
  intro U V he
  have ho : ∀ v, outgoing U.val v=outgoing V.val v := by
    intro v
    by_cases hv : v<n
    · have H := congrFun he (⟨v,hv⟩ : Fin n)
      exact congrArg Subtype.val H
    · have hU : ∀ e∈U.val,e.1<n := fun e h => hbound e (U.property.2.1.mem_iff.mpr h)
      have hV : ∀ e∈V.val,e.1<n := fun e h => hbound e (V.property.2.1.mem_iff.mpr h)
      rw [outgoing_outside _ hU v hv,outgoing_outside _ hV v hv]
  exact Subtype.ext (outgoing_unique_walk U.property.1 V.val t.val V.property.1 ho).1

theorem queuesOf_surjective {n : Nat} (F : List Arc) (s t : Fin n) (P : Fin n → Nat)
    (hn : F.Nodup) (hm : ∀ v : Fin n, v≠t → P v∈outgoing F v.val)
    (hbound : ∀ e∈F,e.1<n) (hf : flow F s.val t.val)
    (hReach : ∀ v : Fin n, ParentPath (pNat t P) t.val v.val) : Function.Surjective (queuesOf F s t P hn hm) := by
  intro Q
  let A := assembleList (List.range n) (QNat Q)
  have hp : A.Perm F := assemble_perm F t P hn hm hbound Q
  have ho (v : Fin n) : outgoing A v.val=(Q v).val := by
    change outgoing (assembleList (List.range n) (QNat Q)) v.val=(Q v).val
    rw [assemble_out _ _ _ List.nodup_range,if_pos (List.mem_range.mpr v.isLt)]
    simp [QNat,v.isLt]
  have hfA : flow A s.val t.val := by
    intro v
    have hOut : outD A v=outD F v := (hp.map Prod.fst).count_eq v
    have hIn : inD A v=inD F v := (hp.map Prod.snd).count_eq v
    rw [hOut,hIn]; exact hf v
  have hr : ∀ v, 0 < outD A v → ParentPath (parentOf A) t.val v := by
    intro v hv
    have hv' : v<n := by
      by_contra H
      have hnil : outgoing A v=[] := by
        change outgoing (assembleList (List.range n) (QNat Q)) v=[]
        rw [assemble_out _ _ _ List.nodup_range,if_neg (fun h => H (List.mem_range.mp h))]
      rw [← outgoing_length,hnil] at hv
      simp at hv
    exact parent_path_map (pNat t P) (parentOf A) t.val
      (fun _ _ h => pNat_match F t P hn hm Q h) (hReach ⟨v,hv'⟩)
  obtain ⟨U,hw,hpU,hord,hUnique⟩ := ordered_queues_unique_trail A s.val t.val hfA hr
  have hLast : ∀ v : Fin n, v≠t → parentOf U v.val=some (P v) := by
    intro v hv
    unfold parentOf
    rw [← hord,ho]
    exact queue_last F t P hn hm Q v hv
  refine ⟨⟨U,hw,hp.symm.trans hpU,hLast⟩,?_⟩
  funext v
  apply Subtype.ext
  change outgoing U v.val=(Q v).val
  rw [← hord,ho]

noncomputable def queueEquiv {n : Nat} (F : List Arc) (s t : Fin n) (P : Fin n → Nat)
    (hn : F.Nodup) (hm : ∀ v : Fin n, v≠t → P v∈outgoing F v.val)
    (hbound : ∀ e∈F,e.1<n) (hf : flow F s.val t.val)
    (hReach : ∀ v : Fin n, ParentPath (pNat t P) t.val v.val) :
    TrailFor F s t P ≃ ((v : Fin n) → QueueAt (fun v => outgoing F v.val) t P v) :=
  Equiv.ofBijective (queuesOf F s t P hn hm) ⟨queuesOf_injective F s t P hn hm hbound,queuesOf_surjective F s t P hn hm hbound hf hReach⟩

noncomputable def trailFintype {n : Nat} (F : List Arc) (s t : Fin n) (P : Fin n → Nat)
    (hn : F.Nodup) (hm : ∀ v : Fin n, v≠t → P v∈outgoing F v.val)
    (hbound : ∀ e∈F,e.1<n) (hf : flow F s.val t.val)
    (hReach : ∀ v : Fin n, ParentPath (pNat t P) t.val v.val) : Fintype (TrailFor F s t P) :=
  Fintype.ofEquiv _ (queueEquiv F s t P hn hm hbound hf hReach).symm

theorem fixed_tree_trail_count {n : Nat} (F : List Arc) (s t : Fin n) (P : Fin n → Nat)
    (hn : F.Nodup) (hm : ∀ v : Fin n, v≠t → P v∈outgoing F v.val)
    (hbound : ∀ e∈F,e.1<n) (hf : flow F s.val t.val)
    (hReach : ∀ v : Fin n, ParentPath (pNat t P) t.val v.val) :
    @Fintype.card _ (trailFintype F s t P hn hm hbound hf hReach) =
      ∏ v : Fin n, if v=t then (outD F v.val).factorial else (outD F v.val-1).factorial := by
  letI := trailFintype F s t P hn hm hbound hf hReach
  rw [Fintype.card_congr (queueEquiv F s t P hn hm hbound hf hReach)]
  rw [queue_family_card _ t P (fun v => outgoing_nodup F v.val hn) hm]
  simp only [outgoing_length]

#print axioms fixed_tree_trail_count
#print axioms assemble_perm
#print axioms pNat_match
end A396659Counting
