import LastExit
set_option warningAsError true
namespace A396659Trail

def outD (A : List Arc) (v : Nat) : Nat := (A.map Prod.fst).count v
def inD (A : List Arc) (v : Nat) : Nat := (A.map Prod.snd).count v
def flow (A : List Arc) (s t : Nat) : Prop := ∀ v, outD A v + (if v = t then 1 else 0) = inD A v + (if v = s then 1 else 0)

theorem walk_flow {s t : Nat} {es : List Arc} (h : Walk s es t) : flow es s t := by
  induction h with
  | nil => intro v; simp [outD,inD]
  | @cons a b t es w ih =>
    intro v
    have H := ih v
    simp only [outD,inD,List.map_cons,List.count_cons,beq_iff_eq]
    simp only [outD,inD] at H
    by_cases ha : a=v <;> by_cases hb : b=v <;>
      by_cases ht : t=v <;> simp_all [eq_comm] <;> omega

theorem residual_flow (F U R : List Arc) (s t q : Nat)
    (hf : flow F s t) (hu : flow U s q)
    (hout : ∀ v, outD F v = outD U v + outD R v)
    (hin : ∀ v, inD F v = inD U v + inD R v) : flow R q t := by
  intro v
  have H1 := hf v
  have H2 := hu v
  rw [hout,hin] at H1
  omega

theorem stuck_is_terminal (R : List Arc) (q t : Nat) (h : flow R q t)
    (stuck : outD R q = 0) : q = t := by
  have H := h q
  by_cases ht : q=t <;> simp_all

inductive ParentPath (parent : Nat → Option Nat) (t : Nat) : Nat → Prop where
  | done : ParentPath parent t t
  | step {v w : Nat} : parent v = some w → ParentPath parent t w → ParentPath parent t v

theorem no_unused_on_parent_path (R : List Arc) (parent : Nat → Option Nat) (t : Nat)
    (bal : flow R t t) (stuck : outD R t = 0)
    (reserve : ∀ v, v ≠ t → 0 < outD R v → ∃ w, parent v = some w ∧ (v,w) ∈ R)
    {v : Nat} (p : ParentPath parent t v) : outD R v = 0 := by
  induction p with
  | done => exact stuck
  | @step v w hp path ih =>
    by_cases hv : v=t
    · simpa [hv] using stuck
    · by_cases H : outD R v = 0
      · exact H
      · have hpv : 0 < outD R v := by omega
        obtain ⟨w',he,hm⟩ := reserve v hv hpv
        rw [hp] at he
        simp at he
        subst w'
        have hIn : 0 < inD R w := List.count_pos_iff.mpr (List.mem_map.mpr ⟨(v,w),hm,rfl⟩)
        have hb := bal w
        omega

theorem residual_empty (R : List Arc) (parent : Nat → Option Nat) (t : Nat)
    (bal : flow R t t) (stuck : outD R t = 0)
    (reserve : ∀ v, v ≠ t → 0 < outD R v → ∃ w, parent v = some w ∧ (v,w) ∈ R)
    (reach : ∀ v, 0 < outD R v → ParentPath parent t v) : R = [] := by
  cases R with
  | nil => rfl
  | cons a R =>
    have hOut : 0 < outD (a::R) a.1 := List.count_pos_iff.mpr
      (List.mem_map.mpr ⟨a,by simp,rfl⟩)
    have H := no_unused_on_parent_path (a::R) parent t bal stuck reserve (reach _ hOut)
    omega

theorem no_premature_stop (F U R : List Arc) (s t q : Nat) (parent : Nat → Option Nat)
    (hf : flow F s t) (hu : flow U s q)
    (hout : ∀ v, outD F v = outD U v + outD R v)
    (hin : ∀ v, inD F v = inD U v + inD R v)
    (stuck : outD R q = 0)
    (reserve : ∀ v, v ≠ t → 0 < outD R v → ∃ w, parent v = some w ∧ (v,w) ∈ R)
    (reach : ∀ v, 0 < outD R v → ParentPath parent t v) : q = t ∧ R = [] := by
  have hr := residual_flow F U R s t q hf hu hout hin
  have he := stuck_is_terminal R q t hr stuck
  subst q
  exact ⟨rfl,residual_empty R parent t hr stuck reserve reach⟩

#print axioms walk_flow
#print axioms no_premature_stop
end A396659Trail
