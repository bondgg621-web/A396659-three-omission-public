import Target
import Bridge
set_option warningAsError true
namespace A396659Trail

def complete (n : Nat) : List Arc := (List.range n).flatMap fun u => (List.range n).map fun v => (u,v)

theorem mem_complete (n : Nat) (e : Arc) : e ∈ complete n ↔ e.1<n ∧ e.2<n := by
  constructor
  · intro h
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    exact ⟨List.mem_range.mp hu,List.mem_range.mp hv⟩
  · rintro ⟨hu,hv⟩
    exact List.mem_flatMap.mpr ⟨e.1,List.mem_range.mpr hu,List.mem_map.mpr ⟨e.2,List.mem_range.mpr hv,Prod.eta _⟩⟩

theorem complete_nodup (n : Nat) : (complete n).Nodup := by
  unfold complete
  apply nodup_flatMap_disjoint _ _ List.nodup_range
  · intro u hu
    exact nodup_map_injective _ _ List.nodup_range (fun a b h => congrArg Prod.snd h)
  · intro a ha b hb hne x hx y hy he
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hx
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hy
    exact hne (congrArg Prod.fst he)

theorem length_complete (n : Nat) : (complete n).length = n*n := by
  simp only [complete,List.length_flatMap,List.length_map,List.length_range,List.map_const']
  have H (k v : Nat) : (List.replicate k v).sum=k*v := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
  exact H n n

theorem count_nodup {α : Type} [DecidableEq α] (L : List α) (e : α) (hn : L.Nodup) :
    L.count e = if e ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨hnot,hL⟩ := List.nodup_cons.mp hn
    rw [List.count_cons,ih hL]
    by_cases he : a=e
    · subst a; simp [hnot]
    · simp [he,Ne.symm he]

theorem perm_nodup_same {α : Type} [DecidableEq α] (A B : List α) (ha : A.Nodup) (hb : B.Nodup)
    (h : ∀ e, e∈A ↔ e∈B) : A.Perm B := by
  apply List.perm_iff_count.mpr
  intro e
  rw [count_nodup A e ha,count_nodup B e hb]
  by_cases he : e∈A
  · simp [he,(h e).mp he]
  · have heB : e ∉ B := fun hb => he ((h e).mpr hb)
    simp [he,heB]

theorem complete_balance (n : Nat) : flow (complete n) 0 0 := by
  have H : ((complete n).map Prod.swap).Perm (complete n) := by
    apply perm_nodup_same _ _ (nodup_map_injective Prod.swap _ (complete_nodup n) (fun a b h => congrArg Prod.swap h)) (complete_nodup n)
    intro e
    constructor
    · intro he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      have h := (mem_complete n a).mp ha
      exact (mem_complete n _).mpr ⟨h.2,h.1⟩
    · intro he
      have h := (mem_complete n e).mp he
      exact List.mem_map.mpr ⟨e.swap,(mem_complete n _).mpr ⟨h.2,h.1⟩,Prod.swap_swap _⟩
  intro v
  have H2 := (H.map Prod.fst).count_eq v
  rw [List.map_map] at H2
  change (List.map Prod.snd (complete n)).count v = (List.map Prod.fst (complete n)).count v at H2
  simp [outD,inD]
  omega

theorem walk_tails_bound {s t : Nat} {U : List Arc} (hw : Walk s U t) (n : Nat) (hs : s<n)
    (h : ∀ e∈U,e.2<n) : ∀ e∈U,e.1<n := by
  induction hw with
  | nil => simp
  | @cons a b t U w ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hs
    · exact ih (h (a,b) (by simp)) (fun e he => h e (List.mem_cons_of_mem _ he)) e he

def missing (n : Nat) (U : List Arc) : List Arc := (complete n).filter (fun e => !U.contains e)

theorem complement_partition (n : Nat) (U : List Arc) (h : U.Nodup)
    (hv : ∀ e∈U, e∈complete n) : (complete n).Perm (U++missing n U) := by
  have hp := List.filter_append_perm (fun e => U.contains e) (complete n)
  have H : ((complete n).filter (fun e => U.contains e)).Perm U := by
    apply perm_nodup_same _ _ ((List.filter_sublist (p := fun e => U.contains e)).nodup (complete_nodup n)) h
    intro e
    simp [List.mem_filter]
    exact fun he => hv e he
  exact hp.symm.trans (H.append_right (missing n U))

theorem prefix_missing_catalog (n : Nat) (hn : 3≤n) (U : List Arc)
    (hp : validPrefix n (n*n-3) 0 [] U) :
    let R := missing n U
    R.length=3 ∧ R.Nodup ∧ (complete n).Perm (U++R) ∧
    ∃ t, Walk 0 U t ∧ A396659General.admissible R t ∧
      (A396659.representatives.filter (A396659.sameOrbit (A396659General.normalize R))).length=1 := by
  obtain ⟨hl,hnd,hvalid,t,hwalk⟩ := hp
  have htt := walk_tails_bound hwalk n (by omega) (fun e he => (hvalid e he).1)
  have hperm := complement_partition n U hnd (fun e he => (mem_complete n e).mpr ⟨htt e he,(hvalid e he).1⟩)
  have hR : (missing n U).length=3 := by
    have H := hperm.length_eq
    rw [length_complete,List.length_append,hl] at H
    have hnn : 3≤n*n := by have h := Nat.le_mul_of_pos_left n (by omega : 0<n); omega
    omega
  have hndR : (missing n U).Nodup := List.filter_sublist.nodup (complete_nodup n)
  have hbal := missing_balance _ _ _ t (complete_balance n) hwalk hperm
  exact ⟨hR,hndR,hperm,t,hwalk,hbal,A396659General.normalized_unique_catalog _ _ hR hndR hbal⟩

#print axioms complete_balance
#print axioms complement_partition
#print axioms prefix_missing_catalog
end A396659Trail
