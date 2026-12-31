import Residual
set_option warningAsError true
namespace A396659Trail

def outgoing (A : List Arc) (v : Nat) : List Nat := A.filterMap fun e => if e.1=v then some e.2 else none

def pop (v : Nat) : List Arc → Option (Nat × List Arc)
  | [] => none
  | e::es => if e.1=v then some (e.2,es) else
    (pop v es).map fun (w,rs) => (w,e::rs)

theorem outgoing_cons (e : Arc) (A : List Arc) (v : Nat) :
    outgoing (e::A) v = if e.1=v then e.2::outgoing A v else outgoing A v := by
  unfold outgoing
  simp only [List.filterMap_cons]
  by_cases h : e.1=v <;> simp [h]

theorem outgoing_append (A B : List Arc) (v : Nat) : outgoing (A++B) v = outgoing A v ++ outgoing B v := by
  simp [outgoing,List.filterMap_append]

theorem outgoing_length (A : List Arc) (v : Nat) : (outgoing A v).length = outD A v := by
  induction A with
  | nil => rfl
  | cons e es ih =>
    rw [outgoing_cons]
    simp [outD,List.count_cons] at *
    split <;> simp_all <;> omega

theorem pop_none (v : Nat) (A : List Arc) (h : pop v A = none) : outgoing A v = [] := by
  induction A with
  | nil => rfl
  | cons e es ih =>
    simp only [pop] at h
    by_cases he : e.1=v
    · simp [he] at h
    · simp [he] at h
      rw [outgoing_cons,if_neg he]
      exact ih h

theorem pop_some (v : Nat) (A : List Arc) (w : Nat) (R : List Arc) (h : pop v A = some (w,R)) :
    A.Perm ((v,w)::R) ∧ ∀ x, outgoing A x = outgoing [(v,w)] x ++ outgoing R x := by
  induction A generalizing R w with
  | nil => simp [pop] at h
  | cons e es ih =>
    by_cases he : e.1=v
    · simp [pop,he] at h
      obtain ⟨hw,hR⟩ := h
      subst w; subst R
      have heq : e = (v,e.2) := Prod.ext he rfl
      rw [← heq]
      exact ⟨List.Perm.refl _,fun x => by rw [← outgoing_append]; rfl⟩
    · simp only [pop,if_neg he] at h
      cases H : pop v es with
      | none => simp [H] at h
      | some p =>
        obtain ⟨w',R'⟩ := p
        rw [H] at h
        change some (w', e::R') = some (w,R) at h
        simp only [Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨hw,hR⟩ := h
        subst w; subst R
        obtain ⟨hp,hout⟩ := ih w' R' H
        constructor
        · exact (hp.cons e).trans (List.Perm.swap (v,w') e R')
        · intro x
          have HH := hout x
          rw [outgoing_cons, outgoing_cons, HH]
          by_cases hx : e.1=x
          · have hne : v ≠ x := by omega
            simp [hx,outgoing_cons,hne,outgoing]
          · simp [outgoing_cons,hx]

def greedy : Nat → Nat → List Arc → List Arc × Nat × List Arc
  | 0,s,A => ([],s,A)
  | fuel+1,s,A => match pop s A with
    | none => ([],s,A)
    | some (w,R) => let (U,q,S) := greedy fuel w R; ((s,w)::U,q,S)

theorem greedy_spec (fuel s : Nat) (A : List Arc) (hlen : A.length ≤ fuel) :
    let (U,q,R) := greedy fuel s A
    Walk s U q ∧ A.Perm (U++R) ∧ (∀ v, outgoing A v = outgoing U v ++ outgoing R v) ∧ outD R q = 0 := by
  induction fuel generalizing s A with
  | zero =>
    have H : A=[] := by cases A <;> simp_all
    subst A
    exact ⟨Walk.nil _,List.Perm.refl _,fun _ => rfl,rfl⟩
  | succ fuel ih =>
    simp only [greedy]
    cases H : pop s A with
    | none =>
      simp only
      refine ⟨Walk.nil _,by simp,fun _ => by simp [outgoing],?_⟩
      rw [← outgoing_length,pop_none _ _ H]; rfl
    | some p =>
      obtain ⟨w,R⟩ := p
      obtain ⟨hp,hout⟩ := pop_some s A w R H
      have hR := hp.length_eq
      simp at hR
      have hlenR : R.length ≤ fuel := by omega
      have HH := ih w R hlenR
      cases G : greedy fuel w R with
      | mk U qr =>
        obtain ⟨q,S⟩ := qr
        rw [G] at HH
        obtain ⟨hwalk,hperm,horder,hstop⟩ := HH
        simp only
        rw [G]
        simp only
        refine ⟨Walk.cons hwalk, hp.trans (hperm.cons (s,w)), ?_,hstop⟩
        intro x
        rw [hout,horder]
        have HE := outgoing_append [(s,w)] U x
        rw [← List.append_assoc,← HE]
        rfl

def parentOf (A : List Arc) (v : Nat) := (outgoing A v).getLast?

theorem parent_lastExit (A : List Arc) (v : Nat) : parentOf A v = (lastExit A v).map Prod.snd := by
  induction A with
  | nil => rfl
  | cons e es ih =>
    unfold parentOf at *
    rw [outgoing_cons]
    cases H : lastExit es v with
    | none =>
      rw [H] at ih
      have hn : outgoing es v = [] := List.getLast?_eq_none_iff.mp ih
      simp [lastExit,H,hn]
      split <;> rfl
    | some p =>
      obtain ⟨i,w⟩ := p
      rw [H] at ih
      have ⟨pre,hpre⟩ := List.getLast?_eq_some_iff.mp ih
      simp only [lastExit,H,Option.map_some]
      by_cases he : e.1=v
      · simp only [he,if_true]
        rw [hpre,← List.cons_append]
        exact List.getLast?_eq_some_iff.mpr ⟨e.2::pre,rfl⟩
      · simp [he,ih]

theorem leads_to_parent {A : List Arc} {t v : Nat} (h : LeadsToRoot A t v) : ParentPath (parentOf A) t v := by
  induction h with
  | root => exact ParentPath.done
  | @step v w i he h ih =>
    apply ParentPath.step _ ih
    rw [parent_lastExit,he]; rfl

theorem trail_parent_reach {s t : Nat} {A : List Arc} (h : Walk s A t) (v : Nat)
    (hv : 0 < outD A v) : ParentPath (parentOf A) t v := by
  cases H : lastExit A v with
  | none =>
    have he := parent_lastExit A v
    rw [H] at he
    have hnil : outgoing A v = [] := List.getLast?_eq_none_iff.mp he
    rw [← outgoing_length,hnil] at hv
    simp at hv
  | some p =>
    obtain ⟨i,w⟩ := p
    exact leads_to_parent (last_exit_reaches_root h H)

theorem greedy_full (A : List Arc) (s t : Nat) (hf : flow A s t)
    (reach : ∀ v, 0 < outD A v → ParentPath (parentOf A) t v) :
    let (U,q,R) := greedy A.length s A
    q = t ∧ R = [] ∧ Walk s U t ∧ A.Perm U ∧ (∀ v, outgoing A v = outgoing U v) := by
  have H := greedy_spec A.length s A (Nat.le_refl _)
  cases G : greedy A.length s A with
  | mk U qr =>
    obtain ⟨q,R⟩ := qr
    rw [G] at H
    obtain ⟨hw,hperm,ho,hstop⟩ := H
    have hOut (v : Nat) : outD A v = outD U v + outD R v := by
      have H := (hperm.map Prod.fst).count_eq v
      simpa [outD,List.map_append,List.count_append] using H
    have hIn (v : Nat) : inD A v = inD U v + inD R v := by
      have H := (hperm.map Prod.snd).count_eq v
      simpa [inD,List.map_append,List.count_append] using H
    have hReserve : ∀ v, v ≠ t → 0 < outD R v → ∃ w, parentOf A v = some w ∧ (v,w) ∈ R := by
      intro v hv hvr
      cases H : (outgoing R v).getLast? with
      | none =>
        have he := List.getLast?_eq_none_iff.mp H
        rw [← outgoing_length,he] at hvr
        simp at hvr
      | some w =>
        refine ⟨w,?_,?_⟩
        · unfold parentOf; rw [ho,List.getLast?_append,H]; rfl
        · obtain ⟨pre,hpre⟩ := List.getLast?_eq_some_iff.mp H
          have hm : w ∈ outgoing R v := by rw [hpre]; simp
          obtain ⟨e,he,hw⟩ := List.mem_filterMap.mp hm
          by_cases ht : e.1 = v
          · simp [ht] at hw
            have heq : e = (v,w) := Prod.ext ht hw
            simpa [heq] using he
          · simp [ht] at hw
    have hr : ∀ v, 0 < outD R v → ParentPath (parentOf A) t v := fun v hp => reach v (by have h := hOut v; omega)
    have ⟨hq,hR⟩ := no_premature_stop A U R s t q (parentOf A) hf (walk_flow hw) hOut hIn hstop hReserve hr
    subst q; subst R
    simp at hperm ho
    exact ⟨rfl,rfl,hw,hperm,fun v => by simpa [outgoing] using ho v⟩

theorem outgoing_unique_walk {s t : Nat} {U : List Arc} (hu : Walk s U t) :
    ∀ V q, Walk s V q → (∀ v, outgoing U v = outgoing V v) → U=V ∧ t=q := by
  induction hu with
  | nil s =>
    intro V q hv ho
    cases hv with
    | nil => exact ⟨rfl,rfl⟩
    | @cons a b q es w =>
      have H := ho s
      simp [outgoing_cons,outgoing] at H
  | @cons a b t U hu ih =>
    intro V q hv ho
    cases hv with
    | nil =>
      have H := ho a
      simp [outgoing_cons,outgoing] at H
    | @cons a c q V hv =>
      have H := ho a
      simp [outgoing_cons] at H
      obtain ⟨he,hs⟩ := H
      subst c
      have ho' : ∀ v, outgoing U v = outgoing V v := by
        intro v
        by_cases he : a=v
        · subst v; exact hs
        · have H := ho v; simpa [outgoing_cons,he] using H
      obtain ⟨hV,hq⟩ := ih V q hv ho'
      subst V; exact ⟨rfl,hq⟩

theorem ordered_queues_unique_trail (A : List Arc) (s t : Nat) (hf : flow A s t)
    (reach : ∀ v, 0 < outD A v → ParentPath (parentOf A) t v) :
    ∃ U, Walk s U t ∧ A.Perm U ∧ (∀ v, outgoing A v = outgoing U v) ∧
      ∀ V, Walk s V t → (∀ v, outgoing A v = outgoing V v) → V = U := by
  have H := greedy_full A s t hf reach
  cases G : greedy A.length s A with
  | mk U qr =>
    obtain ⟨q,R⟩ := qr
    rw [G] at H
    obtain ⟨hq,hR,hw,hp,ho⟩ := H
    refine ⟨U,hw,hp,ho,?_⟩
    intro V hv hov
    exact (outgoing_unique_walk hv U t hw (fun v => (hov v).symm.trans (ho v))).1

#print axioms parent_lastExit
#print axioms trail_parent_reach
#print axioms greedy_full
#print axioms outgoing_unique_walk
#print axioms ordered_queues_unique_trail
#print axioms pop_some
#print axioms greedy_spec
end A396659Trail
