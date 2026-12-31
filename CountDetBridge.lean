import MissingMatrix
import MissingSum
set_option warningAsError true
namespace A396659Counting
open A396659Trail MatrixTreePort Matrix
open scoped BigOperators
variable {n : Nat}
noncomputable def missingArc (M : MissingState n) (h : Fin 3) : Fin n × Fin n := by
  let e := (Finset.equivFinOfCardEq M.property.2.1).symm h
  have hv := (mem_complete n e.val).mp (List.mem_toFinset.mp (M.property.1 e.property))
  exact (⟨e.val.1,hv.1⟩,⟨e.val.2,hv.2⟩)

theorem missingArc_val (M : MissingState n) (h : Fin 3) :
    ((missingArc M h).1.val,(missingArc M h).2.val) =
      ((Finset.equivFinOfCardEq M.property.2.1).symm h).val := rfl

theorem missingArc_inj (M : MissingState n) : Function.Injective (missingArc M) := by
  intro a b he
  apply (Finset.equivFinOfCardEq M.property.2.1).symm.injective
  apply Subtype.ext
  rw [← missingArc_val M a,← missingArc_val M b,he]

theorem missingArc_mem (M : MissingState n) (i j : Fin n) :
    (∃ h, missingArc M h=(i,j)) ↔ (i.val,j.val)∈M.val.1 := by
  constructor
  · rintro ⟨h,he⟩
    have H := ((Finset.equivFinOfCardEq M.property.2.1).symm h).property
    rwa [← missingArc_val M h,he] at H
  · intro hm
    let e : {x // x∈M.val.1} := ⟨(i.val,j.val),hm⟩
    let h := (Finset.equivFinOfCardEq M.property.2.1) e
    refine ⟨h,?_⟩
    have H := missingArc_val M h
    change _ = ((Finset.equivFinOfCardEq M.property.2.1).symm ((Finset.equivFinOfCardEq M.property.2.1) e)).val at H
    rw [Equiv.symm_apply_apply] at H
    exact Prod.ext (Fin.ext (congrArg Prod.fst H)) (Fin.ext (congrArg Prod.snd H))

theorem missingWeight (M : MissingState n) (i j : Fin n) :
    (weights (retained n M.val.1) i j : ℤ) = if (i.val,j.val)∈M.val.1 then 0 else 1 := by
  have H := (mem_complete n (i.val,j.val)).mpr ⟨i.isLt,j.isLt⟩
  simp only [weights,Matrix.of_apply,mem_retained,H,true_and]
  split <;> simp_all

theorem castWeight (M : MissingState n) (i j : Fin n) :
    (↑(weights (retained n M.val.1) i j) : ℚ) = arcWeight (missingArc M) i j := by
  rw [missingWeight,arcWeight]
  by_cases h : (i.val,j.val)∈M.val.1
  · rw [if_pos h,if_pos ((missingArc_mem M i j).mpr h)]; norm_num
  · rw [if_neg h,if_neg (fun he => h ((missingArc_mem M i j).mp he))]; norm_num

theorem castLaplacian (M : MissingState n) (t : Fin n) :
    (Int.castRingHom ℚ).mapMatrix ((laplacian (weights (retained n M.val.1))).submatrix
      (Subtype.val : Nonroot t → Fin n) Subtype.val) =
      (laplacian (Matrix.of (arcWeight (missingArc M)))).submatrix
      (Subtype.val : Nonroot t → Fin n) Subtype.val := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.submatrix_apply]
  change (↑(laplacian (weights (retained n M.val.1)) i.val j.val) : ℚ) = _
  simp only [laplacian_apply,Matrix.of_apply]
  push_cast
  by_cases h : i.val=j.val <;> simp [h,castWeight]

theorem tree_card_small_det (M : MissingState n) (hn : 3≤n) :
    (Fintype.card (TreeFor (retained n M.val.1) M.val.2) : ℚ) =
      (n:ℚ)^(n-2)*((1 : Matrix (Fin 3) (Fin 3) ℚ) - (n:ℚ)⁻¹ • kernel3 M.val.2 (missingArc M)).det := by
  have h := congrArg (Int.castRingHom ℚ) (tree_card_det (retained n M.val.1) M.val.2)
  rw [RingHom.map_det,castLaplacian,small_det _ _ (missingArc_inj M) (by omega)] at h
  exact h.symm
#print axioms tree_card_small_det
end A396659Counting
