import NormalizeKernel
import Mathlib.Data.Finset.Powerset
set_option warningAsError true
namespace A396659Counting
open A396659Trail
open A396659General in
def nonstartSupport {n : Nat} (M : MissingState n) : Finset Nat := (support (absent n M.val.1)).toFinset

theorem support_mem {n : Nat} (M : MissingState n) (v : Nat) :
    v∈nonstartSupport M ↔ A396659General.appears (absent n M.val.1) v ∧ v≠0 := by
  simp [nonstartSupport,A396659General.mem_support]

theorem support_le_three {n : Nat} (M : MissingState n) : (nonstartSupport M).card≤3 := by
  have hlen := (absent_card n M.val.1 M.property.1).trans M.property.2.1
  rw [nonstartSupport,List.toFinset_card_of_nodup (A396659General.support_nodup _)]
  exact A396659General.support_length_le _ _ hlen (state_missing_bal n M)

theorem support_subset {n : Nat} (M : MissingState n) : nonstartSupport M ⊆ (Finset.range n).erase 0 := by
  intro v hv
  obtain ⟨hap,h0⟩ := (support_mem M v).mp hv
  have h : v<n := by
    unfold A396659General.appears A396659General.tails A396659General.heads at hap
    rcases List.mem_append.mp hap with hh|hh
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hh
      exact ((mem_complete n e).mp ((mem_absent n _ e).mp he).1).1
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hh
      exact ((mem_complete n e).mp ((mem_absent n _ e).mp he).1).2
  simp [h,h0]

theorem support_choice_count (n r : Nat) (hn : 0<n) :
    (((Finset.range n).erase 0).powersetCard r).card = (n-1).choose r := by
  rw [Finset.card_powersetCard,Finset.card_erase_of_mem (by simp [hn]),Finset.card_range]

theorem support_choice_mem {n : Nat} (M : MissingState n) :
    nonstartSupport M ∈ ((Finset.range n).erase 0).powersetCard (nonstartSupport M).card :=
  Finset.mem_powersetCard.mpr ⟨support_subset M,rfl⟩

theorem endpoint_in_support {n : Nat} (M : MissingState n) :
    M.val.2.val=0 ∨ M.val.2.val∈nonstartSupport M := by
  by_cases h : M.val.2.val=0
  · exact Or.inl h
  · exact Or.inr ((support_mem M _).mpr ⟨(A396659General.endpoint_appears _ _ (state_missing_bal n M)).resolve_right h,h⟩)
#print axioms support_le_three
#print axioms support_choice_count
end A396659Counting
