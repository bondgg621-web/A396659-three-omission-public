import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.BigOperators
set_option warningAsError true
namespace A396659Counting

def fixedLast (L : List Nat) (a : Nat) : List (List Nat) := (L.erase a).permutations.map (fun U => U++[a])

theorem fixedLast_count (L : List Nat) (a : Nat) (h : a∈L) : (fixedLast L a).length=(L.length-1).factorial := by
  simp [fixedLast,List.length_permutations,List.length_erase_of_mem h]

theorem fixedLast_exact (L U : List Nat) (a : Nat) (h : a∈L) (hn : L.Nodup) :
    U∈fixedLast L a ↔ U.Perm L ∧ U.getLast?=some a := by
  constructor
  · intro hm
    obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hm
    have hp : V.Perm (L.erase a) := List.mem_permutations.mp hV
    refine ⟨?_,List.getLast?_eq_some_iff.mpr ⟨V,rfl⟩⟩
    have hL := List.perm_cons_erase h
    exact (hp.append_right [a]).trans (List.perm_append_comm.trans hL.symm)
  · rintro ⟨hp,hLast⟩
    obtain ⟨V,rfl⟩ := List.getLast?_eq_some_iff.mp hLast
    have hV := hp.nodup_iff.mpr hn
    have ha : a∉V := by
      have hD := (List.nodup_append.mp hV).2.2
      exact fun hmem => hD hmem (by simp)
    have he := hp.erase a
    rw [List.erase_append_right _ ha] at he
    simp at he
    exact List.mem_map.mpr ⟨V,List.mem_permutations.mpr he,rfl⟩

theorem fixedLast_nodup (L : List Nat) (a : Nat) (hn : L.Nodup) : (fixedLast L a).Nodup := by
  unfold fixedLast
  rw [List.Nodup,List.pairwise_map]
  exact (List.nodup_permutations _ (List.erase_sublist.nodup hn)).imp (fun h he => h (List.append_cancel_right he))

def options {n : Nat} (O : Fin n → List Nat) (root : Fin n) (P : Fin n → Nat) (v : Fin n) : List (List Nat) :=
  if v=root then (O v).permutations else fixedLast (O v) (P v)

def QueueAt {n : Nat} (O : Fin n → List Nat) (root : Fin n) (P : Fin n → Nat) (v : Fin n) :=
  {L : List Nat // L ∈ options O root P v}

instance queueAtFintype {n : Nat} (O : Fin n → List Nat) (root : Fin n) (P : Fin n → Nat) (v : Fin n) :
    Fintype (QueueAt O root P v) := Fintype.ofFinset (options O root P v).toFinset (by intro a; change a ∈ (options O root P v).toFinset ↔ a ∈ options O root P v; simp)

theorem options_nodup {n : Nat} (O : Fin n → List Nat) (root : Fin n) (P : Fin n → Nat) (v : Fin n)
    (h : (O v).Nodup) : (options O root P v).Nodup := by
  unfold options
  split
  · exact List.nodup_permutations _ h
  · exact fixedLast_nodup _ _ h

theorem queueAt_card {n : Nat} (O : Fin n → List Nat) (root : Fin n) (P : Fin n → Nat) (v : Fin n)
    (h : (O v).Nodup) (hm : v≠root → P v∈O v) : Fintype.card (QueueAt O root P v) =
      if v=root then (O v).length.factorial else ((O v).length-1).factorial := by
  have H : Fintype.card (QueueAt O root P v) = (options O root P v).toFinset.card :=
    Fintype.card_ofFinset _ (by intro a; change a ∈ (options O root P v).toFinset ↔ a ∈ options O root P v; simp)
  rw [H,List.toFinset_card_of_nodup (options_nodup O root P v h)]
  unfold options
  by_cases hv : v=root
  · simp [hv,List.length_permutations]
  · simp [hv,fixedLast_count _ _ (hm hv)]

theorem queue_family_card {n : Nat} (O : Fin n → List Nat) (root : Fin n) (P : Fin n → Nat)
    (h : ∀ v, (O v).Nodup) (hm : ∀ v, v≠root → P v∈O v) :
    Fintype.card ((v : Fin n) → QueueAt O root P v) =
      ∏ v : Fin n, if v=root then (O v).length.factorial else ((O v).length-1).factorial := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl (fun v _ => queueAt_card O root P v (h v) (hm v))

#print axioms queueAt_card
#print axioms queue_family_card
#print axioms fixedLast_count
#print axioms fixedLast_exact
#print axioms fixedLast_nodup
end A396659Counting
