import PatternSum
set_option warningAsError true
namespace A396659Counting
open A396659General
open scoped BigOperators

def finOut (A : Finset Arc) (v : Nat) := (A.filter (fun e => e.1=v)).card
def finIn (A : Finset Arc) (v : Nat) := (A.filter (fun e => e.2=v)).card

theorem finOut_eq (A : Finset Arc) (v : Nat) : finOut A v=outD A.toList v := by
  rw [outD_eq,A396659.outDeg,←List.toFinset_card_of_nodup (List.filter_sublist.nodup (Finset.nodup_toList A)),List.toFinset_filter,Finset.toList_toFinset]
  simp [finOut]
theorem finIn_eq (A : Finset Arc) (v : Nat) : finIn A v=inD A.toList v := by
  rw [inD_eq,A396659.inDeg,←List.toFinset_card_of_nodup (List.filter_sublist.nodup (Finset.nodup_toList A)),List.toFinset_filter,Finset.toList_toFinset]
  simp [finIn]

def finiteOK (r : Nat) (P : Finset Arc × Nat) : Bool :=
    (List.range (r+1)).all (fun v => decide (finOut P.1 v + (if v=0 then 1 else 0) = finIn P.1 v + (if v=P.2 then 1 else 0))) &&
    decide (∀ v ∈ standardSupport r, ∃ e ∈ P.1, e.1=v ∨ e.2=v)

def catalog (r : Nat) : Finset (Finset Arc × Nat) :=
  (((Finset.range (r+1) ×ˢ Finset.range (r+1)).powersetCard 3) ×ˢ Finset.range (r+1)).filter
     (fun p => finiteOK r p)

theorem support_insert_range (r : Nat) : insert 0 (standardSupport r)=Finset.range (r+1) :=
  Finset.insert_erase (by simp)

theorem finiteOK_iff (r : Nat) (P : Finset Arc × Nat) :
    P∈catalog r ↔ P.1.card=3 ∧
    (∀ e∈P.1, e.1∈insert 0 (standardSupport r) ∧ e.2∈insert 0 (standardSupport r)) ∧
    (∀ v∈standardSupport r, ∃ e∈P.1, e.1=v ∨ e.2=v) ∧
    P.2∈insert 0 (standardSupport r) ∧ admissible P.1.toList P.2 := by
  rw [support_insert_range]
  simp only [catalog,Finset.mem_filter,Finset.mem_product,Finset.mem_powersetCard,finiteOK,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hsub,hcard⟩,ht⟩,⟨hb,hu⟩⟩
    refine ⟨hcard,fun e he => Finset.mem_product.mp (hsub he),hu,ht,?_⟩
    intro v
    by_cases hv : v∈Finset.range (r+1)
    · simpa only [finOut_eq,finIn_eq] using hb v (by simpa using hv)
    · have h0 : v≠0 := fun h => hv (by simp [h])
      have ht' : v≠P.2 := fun h => hv (h ▸ ht)
      have ho : finOut P.1 v=0 := by
        unfold finOut
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro e he
        obtain ⟨he,heq⟩ := Finset.mem_filter.mp he
        exact hv (heq ▸ (Finset.mem_product.mp (hsub he)).1)
      have hi : finIn P.1 v=0 := by
        unfold finIn
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro e he
        obtain ⟨he,heq⟩ := Finset.mem_filter.mp he
        exact hv (heq ▸ (Finset.mem_product.mp (hsub he)).2)
      rw [finOut_eq] at ho
      rw [finIn_eq] at hi
      simp [ho,hi,h0,ht']
  · rintro ⟨hcard,hsub,hu,ht,hb⟩
    exact ⟨⟨⟨fun e he => Finset.mem_product.mpr (hsub e he),hcard⟩,ht⟩,
      ⟨fun v _ => by simpa only [finOut_eq,finIn_eq] using hb v,hu⟩⟩

def catalogEquiv (r : Nat) : Pattern (standardSupport r) ≃ {P // P∈catalog r} :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun p => (finiteOK_iff r p).symm)

#print axioms catalogEquiv
end A396659Counting
