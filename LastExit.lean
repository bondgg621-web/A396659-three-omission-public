import Lean
set_option warningAsError true
namespace A396659Trail
abbrev Arc := Nat × Nat
inductive Walk : Nat → List Arc → Nat → Prop where
  | nil (v) : Walk v [] v
  | cons {u v t : Nat} {es : List Arc} : Walk v es t → Walk u ((u,v)::es) t

def lastExit : List Arc → Nat → Option (Nat × Nat)
  | [], _ => none
  | e :: es, v => match lastExit es v with
    | some (i,w) => some (i+1,w)
    | none => if e.1 = v then some (0,e.2) else none

theorem exit_index_lt (es : List Arc) (v i w : Nat)
    (h : lastExit es v = some (i,w)) : i < es.length := by
  induction es generalizing i w with
  | nil => simp [lastExit] at h
  | cons e es ih =>
    cases H : lastExit es v with
    | none =>
      by_cases he : e.1 = v
      · simp [lastExit,H,he] at h
        simp only [List.length_cons]
        omega
      · simp [lastExit,H,he] at h
    | some j =>
      obtain ⟨j,z⟩ := j
      simp [lastExit,H] at h
      have hb := ih j z H
      simp only [List.length_cons]
      omega

theorem head_exit (u v : Nat) (es : List Arc) : ∃ i w, lastExit ((u,v)::es) u = some (i,w) := by
  simp only [lastExit]
  cases H : lastExit es u with
  | none => exact ⟨0,v,by simp⟩
  | some p => obtain ⟨i,w⟩ := p; exact ⟨i+1,w,rfl⟩

theorem exit_exists_of_ne {s t : Nat} {es : List Arc} (walk : Walk s es t) (h : s ≠ t) :
    ∃ i w, lastExit es s = some (i,w) := by
  cases walk with
  | nil => exact False.elim (h rfl)
  | cons => exact head_exit _ _ _

theorem exit_increases {s t : Nat} {es : List Arc} (walk : Walk s es t)
    (v i w : Nat) (h : lastExit es v = some (i,w)) (hne : w ≠ t) :
    ∃ j z, lastExit es w = some (j,z) ∧ i < j := by
  induction walk generalizing v i w with
  | nil => simp [lastExit] at h
  | @cons a b t es walk ih =>
    cases H : lastExit es v with
    | none =>
      by_cases hv : a = v
      · simp [lastExit,H,hv] at h
        obtain ⟨hi,hw⟩ := h
        subst i; subst w
        obtain ⟨j,z,hj⟩ := exit_exists_of_ne walk hne
        exact ⟨j+1,z,by simp [lastExit,hj]⟩
      · simp [lastExit,H,hv] at h
    | some p =>
      obtain ⟨i',w'⟩ := p
      simp [lastExit,H] at h
      obtain ⟨hi,hw⟩ := h
      subst i; subst w
      obtain ⟨j,z,hj,hlt⟩ := ih v i' w' H hne
      exact ⟨j+1,z,by simp [lastExit,hj],by omega⟩

inductive LeadsToRoot (es : List Arc) (t : Nat) : Nat → Prop where
  | root : LeadsToRoot es t t
  | step {v w i : Nat} : lastExit es v = some (i,w) → LeadsToRoot es t w → LeadsToRoot es t v

theorem leads_with_fuel {s t : Nat} {es : List Arc} (walk : Walk s es t) (fuel : Nat) :
    ∀ v i w, lastExit es v = some (i,w) → es.length-i ≤ fuel → LeadsToRoot es t v := by
  induction fuel with
  | zero =>
    intro v i w h hf
    have H := exit_index_lt es v i w h
    omega
  | succ fuel ih =>
    intro v i w h hf
    apply LeadsToRoot.step h
    by_cases hw : w = t
    · subst w; exact LeadsToRoot.root
    · obtain ⟨j,z,hj,hlt⟩ := exit_increases walk v i w h hw
      have H := exit_index_lt es w j z hj
      exact ih w j z hj (by omega)

theorem last_exit_reaches_root {s t : Nat} {es : List Arc} (walk : Walk s es t)
    {v i w : Nat} (h : lastExit es v = some (i,w)) : LeadsToRoot es t v :=
  leads_with_fuel walk es.length v i w h (by omega)

#print axioms exit_index_lt
#print axioms exit_increases
#print axioms last_exit_reaches_root
end A396659Trail
