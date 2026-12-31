import Partition
set_option warningAsError true
namespace A396659Trail

theorem outgoing_one_tail (V : List Nat) (u v : Nat) :
    outgoing (V.map fun w => (u,w)) v = if u=v then V else [] := by
  induction V with
  | nil => simp [outgoing]
  | cons a V ih =>
    simp only [List.map_cons,outgoing_cons,ih]
    by_cases he : u=v <;> simp [he]

theorem outgoing_all_tails (U V : List Nat) (v : Nat) (h : U.Nodup) :
    outgoing (U.flatMap fun u => V.map fun w => (u,w)) v = if v∈U then V else [] := by
  induction U with
  | nil => simp [outgoing]
  | cons a U ih =>
    obtain ⟨hnot,hU⟩ := List.nodup_cons.mp h
    simp only [List.flatMap_cons,outgoing_append,outgoing_one_tail,ih hU]
    by_cases he : a=v
    · subst a; simp [hnot]
    · simp [he,Ne.symm he]

theorem outD_complete (n v : Nat) : outD (complete n) v = if v<n then n else 0 := by
  rw [← outgoing_length]
  unfold complete
  rw [outgoing_all_tails _ _ _ List.nodup_range]
  by_cases hv : v<n <;> simp [hv]

theorem inD_complete (n v : Nat) : inD (complete n) v = if v<n then n else 0 := by
  have h := complete_balance n v
  rw [outD_complete] at h
  omega

theorem all_same_of_full_count {α : Type} [DecidableEq α] (L : List α) (x : α)
    (h : L.count x = L.length) : ∀ y∈L, y=x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.count_cons,List.length_cons] at h
    have hbound : L.count x ≤ L.length := List.count_le_length
    by_cases ha : a=x
    · have hL : L.count x=L.length := by simp [ha] at h; omega
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ha
      · exact ih hL y hy
    · simp [ha] at h; omega

theorem inD_count_loop (R : List Arc) (v : Nat) (ha : ∀ e∈R,e.1=v) : inD R v = R.count (v,v) := by
  induction R with
  | nil => rfl
  | cons e R ih =>
    have he := ha e (by simp)
    have ih' := ih (fun a hm => ha a (List.mem_cons_of_mem _ hm))
    unfold inD at *
    simp only [List.map_cons,List.count_cons,beq_iff_eq,Prod.ext_iff,he,true_and,ih']

theorem count_pair_nodup (R : List Arc) (e : Arc) (h : R.Nodup) : R.count e ≤ 1 := by
  induction R with
  | nil => simp
  | cons a R ih =>
    obtain ⟨hnot,hR⟩ := List.nodup_cons.mp h
    rw [List.count_cons]
    by_cases ha : a=e
    · subst a
      rw [List.count_eq_zero_of_not_mem hnot]
      simp
    · simp [ha]
      exact ih hR

theorem three_missing_tail_le_two (R : List Arc) (t v : Nat) (hr : R.length=3)
    (hnd : R.Nodup) (hbal : A396659General.admissible R t) : outD R v ≤ 2 := by
  have hl : outD R v ≤ 3 := by simpa [outD,hr] using (List.count_le_length (a := v) (l := R.map Prod.fst))
  by_cases H : outD R v=3
  · have Hfull : (R.map Prod.fst).count v=(R.map Prod.fst).length := by simpa [outD,hr] using H
    have ha (e : Arc) (he : e∈R) : e.1=v := all_same_of_full_count _ _ Hfull _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    have hIn := inD_count_loop R v ha
    have hLoop := count_pair_nodup R (v,v) hnd
    have hB := hbal v
    change outD R v + (if v=0 then 1 else 0) = inD R v + (if v=t then 1 else 0) at hB
    rw [H,hIn] at hB
    split at hB <;> split at hB <;> omega
  · omega

theorem retained_outdegree (n : Nat) (R A : List Arc) (v : Nat) (hv : v<n)
    (hp : (complete n).Perm (A++R)) : outD A v=n-outD R v := by
  have H := (hp.map Prod.fst).count_eq v
  have H' : outD (complete n) v = outD A v+outD R v := by simpa [outD,List.map_append,List.count_append] using H
  rw [outD_complete,if_pos hv] at H'
  omega

theorem retained_positive (n : Nat) (R A : List Arc) (t v : Nat) (hn : 3≤n) (hv : v<n)
    (hr : R.length=3) (hnd : R.Nodup) (hbal : A396659General.admissible R t)
    (hp : (complete n).Perm (A++R)) : 0<outD A v := by
  have H := three_missing_tail_le_two R t v hr hnd hbal
  rw [retained_outdegree n R A v hv hp]
  omega

#print axioms three_missing_tail_le_two
#print axioms retained_positive
#print axioms outD_complete
#print axioms inD_complete
end A396659Trail
