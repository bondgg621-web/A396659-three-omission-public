import Greedy
import Support
set_option warningAsError true
namespace A396659Trail

def collision (s : Nat) (W : List Arc) : Prop := ∃ U t w, W = U ++ [(t,w)] ∧ Walk s U t ∧ U.Nodup ∧ (t,w) ∈ U

theorem last_split_unique (U V : List Arc) (e f : Arc) (h : U++[e]=V++[f]) : U=V ∧ e=f := by
  have H := congrArg List.getLast? h
  simp [List.getLast?_append] at H
  subst f
  exact ⟨List.append_cancel_right h,rfl⟩

theorem repeat_choices (U : List Arc) (t w : Nat) : w ∈ outgoing U t ↔ (t,w) ∈ U := by
  constructor
  · intro hm
    obtain ⟨e,he,hf⟩ := List.mem_filterMap.mp hm
    by_cases h : e.1=t
    · simp [h] at hf
      have heq : e=(t,w) := Prod.ext h hf
      simpa [heq] using he
    · simp [h] at hf
  · intro h
    exact List.mem_filterMap.mpr ⟨(t,w),h,by simp⟩

theorem missing_balance (F U R : List Arc) (t : Nat)
    (hf : flow F 0 0) (hu : Walk 0 U t) (hp : F.Perm (U++R)) :
    A396659General.admissible R t := by
  have hOut (v : Nat) : outD F v = outD U v + outD R v := by
    simpa [outD,List.map_append,List.count_append] using (hp.map Prod.fst).count_eq v
  have hIn (v : Nat) : inD F v = inD U v + inD R v := by
    simpa [inD,List.map_append,List.count_append] using (hp.map Prod.snd).count_eq v
  exact residual_flow F U R 0 0 t hf (walk_flow hu) hOut hIn

theorem four_members_length {α : Type} [DecidableEq α] (L : List α) (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L) : 4 ≤ L.length := by
  have hBound : L.count a + L.count b + L.count c + L.count d ≤ L.length := by
    clear ha hb hc hd
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.count_cons,List.length_cons,beq_iff_eq]
      by_cases h1 : x=a <;> by_cases h2 : x=b <;> by_cases h3 : x=c <;> by_cases h4 : x=d <;>
        simp_all <;> omega
  have h1 := List.count_pos_iff.mpr ha
  have h2 := List.count_pos_iff.mpr hb
  have h3 := List.count_pos_iff.mpr hc
  have h4 := List.count_pos_iff.mpr hd
  omega

def visited (U : List Arc) (v : Nat) : Prop := ∃ e ∈ U, e.1=v ∨ e.2=v

theorem three_missing_all_visited (n v : Nat) (hn : 3 ≤ n) (hv : v<n)
    (U R : List Arc) (hr : R.length=3)
    (cover : ∀ a b, a<n → b<n → (a,b)∈U ∨ (a,b)∈R) : visited U v := by
  have other : ∃ a b : Nat, a<n ∧ b<n ∧ a≠v ∧ b≠v ∧ a≠b := by
    by_cases h0 : v=0
    · exact ⟨1,2,by omega,by omega,by omega,by omega,by omega⟩
    · by_cases h1 : v=1
      · exact ⟨0,2,by omega,by omega,by omega,by omega,by omega⟩
      · exact ⟨0,1,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨a,b,ha,hb,haV,hbV,hab⟩ := other
  by_cases H : visited U v
  · exact H
  · have hr1 : (v,v)∈R := (cover v v hv hv).resolve_left (fun hu => H ⟨(v,v),hu,Or.inl rfl⟩)
    have hr2 : (v,a)∈R := (cover v a hv ha).resolve_left (fun hu => H ⟨(v,a),hu,Or.inl rfl⟩)
    have hr3 : (a,v)∈R := (cover a v ha hv).resolve_left (fun hu => H ⟨(a,v),hu,Or.inr rfl⟩)
    have hr4 : (v,b)∈R := (cover v b hv hb).resolve_left (fun hu => H ⟨(v,b),hu,Or.inl rfl⟩)
    have h4 := four_members_length R (v,v) (v,a) (a,v) (v,b)
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) hr1 hr2 hr3 hr4
    omega

#print axioms last_split_unique
#print axioms repeat_choices
#print axioms missing_balance
#print axioms three_missing_all_visited
end A396659Trail
