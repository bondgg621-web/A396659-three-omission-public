import PatternWeight
set_option warningAsError true
namespace A396659Counting
open A396659Trail Matrix
open scoped BigOperators

theorem patTail_eq {n : Nat} (M : MissingState n) (v : Fin n) :
    patTail (toPattern M) v.val=missingTail M v := by
  exact ((absent_toList_perm M.val.1 M.property.1).map Prod.fst).count_eq v.val |>.symm

theorem patDet_eq {n : Nat} (M : MissingState n) :
    patDet n (toPattern M)=((1 : Matrix (Fin 3) (Fin 3) ℚ) - (n:ℚ)⁻¹ • kernel3 M.val.2 (missingArc M)).det := by
  unfold patDet
  rw [kernel_nat]
  rfl

theorem outside_support_factor {n : Nat} (M : MissingState n) (v : Fin n)
    (h : v.val∉insert 0 (nonstartSupport M)) :
    dropFactor n (missingTail M v)=1 := by
  have h0 : v.val≠0 := fun h0 => h (by simp [h0])
  have hn : ¬ A396659General.appears (absent n M.val.1) v.val :=
    fun hv => h (Finset.mem_insert_of_mem ((support_mem M _).mpr ⟨hv,h0⟩))
  have htail : v.val∉(absent n M.val.1).map Prod.fst :=
    fun he => hn (List.mem_append.mpr (Or.inl he))
  simp [dropFactor,missingTail,outD,List.count_eq_zero_of_not_mem htail]

theorem prod_eq_pattern {n : Nat} (M : MissingState n) :
    (∏ v : Fin n, dropFactor n (missingTail M v)) =
    ∏ v ∈ insert 0 (nonstartSupport M), dropFactor n (patTail (toPattern M) v) := by
  let S := Finset.univ.filter (fun v : Fin n => v.val∈insert 0 (nonstartSupport M))
  have H : (∏ v ∈ S, dropFactor n (missingTail M v)) = ∏ v : Fin n, dropFactor n (missingTail M v) := by
    apply Finset.prod_subset (Finset.subset_univ S)
    intro v _ hv
    apply outside_support_factor M v
    simpa [S] using hv
  rw [← H]
  apply Finset.prod_bij (fun v _ => v.val)
  · intro v hv
    simpa [S] using hv
  · intro a _ b _ h
    exact Fin.ext h
  · intro v hv
    have hlt : v<n := by
      rcases Finset.mem_insert.mp hv with rfl|hv'
      · exact Nat.zero_lt_of_lt M.val.2.isLt
      · exact Finset.mem_range.mp (Finset.mem_of_mem_erase (support_subset M hv'))
    exact ⟨⟨v,hlt⟩,by simpa [S] using hv,rfl⟩
  · intro v _
    rw [patTail_eq M v]

theorem normalized_eq_pattern {n : Nat} (M : MissingState n) :
    normalizedSummand M=patWeight n (toPattern M) := by
  unfold normalizedSummand patWeight
  rw [patDet_eq,prod_eq_pattern]
  change _ = _ * ((n:ℚ)-(patTail (toPattern M) M.val.2.val:ℚ))^2 / _
  rw [patTail_eq]

#print axioms normalized_eq_pattern
end A396659Counting
