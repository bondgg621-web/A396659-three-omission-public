import PatternTransport
set_option warningAsError true
namespace A396659Counting
open A396659Trail

theorem absent_toList_perm {n : Nat} (S : Finset Arc) (h : S ⊆ (complete n).toFinset) :
    (absent n S).Perm S.toList := by
  apply perm_nodup_same _ _ (List.filter_sublist.nodup (complete_nodup n)) (Finset.nodup_toList S)
  intro e
  simp [mem_absent]
  exact fun he => List.mem_toFinset.mp (h he)

theorem missing_from_admissible {n : Nat} (S : Finset Arc) (t : Fin n)
    (hs : S ⊆ (complete n).toFinset) (ha : A396659General.admissible S.toList t.val) :
    flow (retained n S) 0 t.val := by
  have h := (perm_admissible (absent_toList_perm S hs) _).mpr ha
  have hp := complement_perm n S
  have ho v : outD (complete n) v=outD (retained n S) v+outD (absent n S) v := by
    simpa [outD,List.map_append,List.count_append] using (hp.map Prod.fst).count_eq v
  have hi v : inD (complete n) v=inD (retained n S) v+inD (absent n S) v := by
    simpa [inD,List.map_append,List.count_append] using (hp.map Prod.snd).count_eq v
  intro v
  have hh := complete_balance n v
  have hh2 := h v
  change outD (absent n S) v + (if v=0 then 1 else 0) = inD (absent n S) v + (if v=t.val then 1 else 0) at hh2
  rw [ho,hi] at hh
  omega

def toPattern {n : Nat} (M : MissingState n) : Pattern (nonstartSupport M) := by
  refine ⟨(M.val.1,M.val.2.val),M.property.2.1,?_,?_,?_,?_⟩
  · intro e he
    have h := (mem_absent n M.val.1 e).mpr ⟨List.mem_toFinset.mp (M.property.1 he),he⟩
    have hh := A396659General.arc_appears _ _ h
    have H (v : Nat) (hv : A396659General.appears (absent n M.val.1) v) : v∈insert 0 (nonstartSupport M) := by
      by_cases h0 : v=0
      · simp [h0]
      · exact Finset.mem_insert_of_mem ((support_mem M _).mpr ⟨hv,h0⟩)
    exact ⟨H _ hh.1,H _ hh.2⟩
  · intro v hv
    obtain ⟨hh,_⟩ := (support_mem M v).mp hv
    unfold A396659General.appears A396659General.tails A396659General.heads at hh
    rcases List.mem_append.mp hh with hm|hm
    · obtain ⟨e,he,heq⟩ := List.mem_map.mp hm
      exact ⟨e,((mem_absent _ _ _).mp he).2,Or.inl heq⟩
    · obtain ⟨e,he,heq⟩ := List.mem_map.mp hm
      exact ⟨e,((mem_absent _ _ _).mp he).2,Or.inr heq⟩
  · exact Finset.mem_insert.mpr (endpoint_in_support M)
  · exact (perm_admissible (absent_toList_perm _ M.property.1) _).mp (state_missing_bal n M)

def fromPattern {n : Nat} (hn : 0<n) (S : Finset Nat) (hs : S ⊆ (Finset.range n).erase 0)
    (P : Pattern S) : MissingState n := by
  have hbound (v : Nat) (hv : v∈insert 0 S) : v<n := by
    rcases Finset.mem_insert.mp hv with rfl|hm
    · exact hn
    · exact Finset.mem_range.mp (Finset.mem_of_mem_erase (hs hm))
  let t : Fin n := ⟨P.val.2,hbound _ P.property.2.2.2.1⟩
  have hsub : P.val.1 ⊆ (complete n).toFinset := by
    intro e he
    have h := P.property.2.1 e he
    exact List.mem_toFinset.mpr ((mem_complete n e).mpr ⟨hbound _ h.1,hbound _ h.2⟩)
  exact ⟨(P.val.1,t),hsub,P.property.1,missing_from_admissible _ _ hsub P.property.2.2.2.2⟩

theorem fromPattern_support {n : Nat} (hn : 0<n) (S : Finset Nat) (hs : S ⊆ (Finset.range n).erase 0)
    (P : Pattern S) : nonstartSupport (fromPattern hn S hs P)=S := by
  let M := fromPattern hn S hs P
  ext v
  rw [support_mem M]
  change A396659General.appears (absent n P.val.1) v ∧ v≠0 ↔ v∈S
  constructor
  · rintro ⟨ha,h0⟩
    unfold A396659General.appears A396659General.tails A396659General.heads at ha
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact (Finset.mem_insert.mp (P.property.2.1 e ((mem_absent _ _ _).mp he).2).1).resolve_left h0
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact (Finset.mem_insert.mp (P.property.2.1 e ((mem_absent _ _ _).mp he).2).2).resolve_left h0
  · intro hv
    obtain ⟨e,he,hv'⟩ := P.property.2.2.1 v hv
    have he' : e∈absent n P.val.1 := (mem_absent _ _ _).mpr ⟨List.mem_toFinset.mp (M.property.1 he),he⟩
    refine ⟨?_,(Finset.mem_erase.mp (hs hv)).1⟩
    unfold A396659General.appears A396659General.tails A396659General.heads
    apply List.mem_append.mpr
    rcases hv' with h|h
    · exact Or.inl (List.mem_map.mpr ⟨e,he',h⟩)
    · exact Or.inr (List.mem_map.mpr ⟨e,he',h⟩)

theorem fromPattern_toPattern {n : Nat} (hn : 0<n) (M : MissingState n) :
    fromPattern hn (nonstartSupport M) (support_subset M) (toPattern M)=M := by
  apply Subtype.ext
  exact Prod.ext rfl (Fin.ext rfl)
def SupportSet (n : Nat) := {S : Finset Nat // S ⊆ (Finset.range n).erase 0 ∧ S.card≤3}

def toSupportPattern {n : Nat} (M : MissingState n) : Σ S : SupportSet n, Pattern S.val :=
  ⟨⟨nonstartSupport M,support_subset M,support_le_three M⟩,toPattern M⟩

def forgetSupport {n : Nat} (P : Σ S : SupportSet n, Pattern S.val) : Finset Arc × Nat := P.2.val

theorem toSupportPattern_injective {n : Nat} : Function.Injective (@toSupportPattern n) := by
  intro M N h
  have H := congrArg forgetSupport h
  change (M.val.1,M.val.2.val)=(N.val.1,N.val.2.val) at H
  apply Subtype.ext
  exact Prod.ext (congrArg (fun x : Finset Arc × Nat => x.1) H) (Fin.ext (congrArg (fun x : Finset Arc × Nat => x.2) H))

theorem toSupportPattern_surjective {n : Nat} (hn : 0<n) : Function.Surjective (@toSupportPattern n) := by
  rintro ⟨S,P⟩
  let M := fromPattern hn S.val S.property.1 P
  refine ⟨M,?_⟩
  have h : (toSupportPattern M).1=S := Subtype.ext (fromPattern_support hn _ _ P)
  apply Sigma.ext h
  generalize hM : toSupportPattern M = Q at h
  have he : forgetSupport Q = P.val := by
    rw [← hM]
    rfl
  cases Q with
  | mk S' Q =>
    change S'=S at h
    subst S'
    exact heq_of_eq (Subtype.ext he)

noncomputable def supportPatternEquiv (n : Nat) (hn : 0<n) :
    MissingState n ≃ Σ S : SupportSet n, Pattern S.val :=
  Equiv.ofBijective _ ⟨toSupportPattern_injective,toSupportPattern_surjective hn⟩

#print axioms supportPatternEquiv
#print axioms fromPattern_support
#print axioms fromPattern_toPattern
end A396659Counting
