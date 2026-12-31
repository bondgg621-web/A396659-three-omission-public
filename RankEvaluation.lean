import RawList
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000
set_option warningAsError true
namespace A396659Counting
open scoped BigOperators
theorem term_1_0 (n : Nat) : rawWeight n 1 ((0, 0),(0, 1),(1, 0),0) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-2)^2/((n:ℚ)^2*((((n:ℚ)-1)*((n:ℚ)-2))*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((0, 0),(0, 1),(1, 0),0)).1 0=2 := by decide
  have h1 : finOut (rawSet ((0, 0),(0, 1),(1, 0),0)).1 1=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_1_1 (n : Nat) : rawWeight n 1 ((0, 0),(1, 0),(1, 1),1) = ((1)*((n:ℚ)⁻¹)^0)*((n:ℚ)-2)^2/((n:ℚ)^2*(((n:ℚ)-1)*(((n:ℚ)-1)*((n:ℚ)-2)))) := by
  have h0 : finOut (rawSet ((0, 0),(1, 0),(1, 1),1)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 0),(1, 0),(1, 1),1)).1 1=2 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,dropFactor]
  norm_num [rawDet,rawK]
theorem term_1_2 (n : Nat) : rawWeight n 1 ((0, 1),(1, 0),(1, 1),0) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(((n:ℚ)-1)*(((n:ℚ)-1)*((n:ℚ)-2)))) := by
  have h0 : finOut (rawSet ((0, 1),(1, 0),(1, 1),0)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 1),(1, 0),(1, 1),0)).1 1=2 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_0 (n : Nat) : rawWeight n 2 ((0, 0),(1, 0),(2, 1),2) = ((1)*((n:ℚ)⁻¹)^0 + (-1)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((0, 0),(1, 0),(2, 1),2)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 0),(1, 0),(2, 1),2)).1 1=1 := by decide
  have h2 : finOut (rawSet ((0, 0),(1, 0),(2, 1),2)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_1 (n : Nat) : rawWeight n 2 ((0, 0),(1, 0),(2, 2),1) = ((1)*((n:ℚ)⁻¹)^0)*((n:ℚ)-1)^2/((n:ℚ)^2*(((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((0, 0),(1, 0),(2, 2),1)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 0),(1, 0),(2, 2),1)).1 1=1 := by decide
  have h2 : finOut (rawSet ((0, 0),(1, 0),(2, 2),1)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
theorem term_2_2 (n : Nat) : rawWeight n 2 ((0, 0),(1, 1),(2, 0),2) = ((1)*((n:ℚ)⁻¹)^0)*((n:ℚ)-1)^2/((n:ℚ)^2*(((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((0, 0),(1, 1),(2, 0),2)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 0),(1, 1),(2, 0),2)).1 1=1 := by decide
  have h2 : finOut (rawSet ((0, 0),(1, 1),(2, 0),2)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
theorem term_2_3 (n : Nat) : rawWeight n 2 ((0, 0),(1, 1),(2, 2),0) = ((1)*((n:ℚ)⁻¹)^0)*((n:ℚ)-1)^2/((n:ℚ)^2*(((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((0, 0),(1, 1),(2, 2),0)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 0),(1, 1),(2, 2),0)).1 1=1 := by decide
  have h2 : finOut (rawSet ((0, 0),(1, 1),(2, 2),0)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
theorem term_2_4 (n : Nat) : rawWeight n 2 ((0, 0),(1, 2),(2, 0),1) = ((1)*((n:ℚ)⁻¹)^0 + (-1)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((0, 0),(1, 2),(2, 0),1)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 0),(1, 2),(2, 0),1)).1 1=1 := by decide
  have h2 : finOut (rawSet ((0, 0),(1, 2),(2, 0),1)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_5 (n : Nat) : rawWeight n 2 ((0, 0),(1, 2),(2, 1),0) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((0, 0),(1, 2),(2, 1),0)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 0),(1, 2),(2, 1),0)).1 1=1 := by decide
  have h2 : finOut (rawSet ((0, 0),(1, 2),(2, 1),0)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_6 (n : Nat) : rawWeight n 2 ((0, 1),(1, 0),(2, 0),2) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((0, 1),(1, 0),(2, 0),2)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 1),(1, 0),(2, 0),2)).1 1=1 := by decide
  have h2 : finOut (rawSet ((0, 1),(1, 0),(2, 0),2)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_7 (n : Nat) : rawWeight n 2 ((0, 1),(1, 0),(2, 2),0) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((0, 1),(1, 0),(2, 2),0)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 1),(1, 0),(2, 2),0)).1 1=1 := by decide
  have h2 : finOut (rawSet ((0, 1),(1, 0),(2, 2),0)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_8 (n : Nat) : rawWeight n 2 ((0, 1),(1, 2),(2, 0),0) = ((1)*((n:ℚ)⁻¹)^0 + (-3)*((n:ℚ)⁻¹)^1 + (3)*((n:ℚ)⁻¹)^2)*((n:ℚ)-1)^2/((n:ℚ)^2*(((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((0, 1),(1, 2),(2, 0),0)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 1),(1, 2),(2, 0),0)).1 1=1 := by decide
  have h2 : finOut (rawSet ((0, 1),(1, 2),(2, 0),0)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_9 (n : Nat) : rawWeight n 2 ((0, 2),(1, 0),(2, 0),1) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((0, 2),(1, 0),(2, 0),1)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 2),(1, 0),(2, 0),1)).1 1=1 := by decide
  have h2 : finOut (rawSet ((0, 2),(1, 0),(2, 0),1)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_10 (n : Nat) : rawWeight n 2 ((0, 2),(1, 0),(2, 1),0) = ((1)*((n:ℚ)⁻¹)^0 + (-3)*((n:ℚ)⁻¹)^1 + (3)*((n:ℚ)⁻¹)^2)*((n:ℚ)-1)^2/((n:ℚ)^2*(((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((0, 2),(1, 0),(2, 1),0)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 2),(1, 0),(2, 1),0)).1 1=1 := by decide
  have h2 : finOut (rawSet ((0, 2),(1, 0),(2, 1),0)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_11 (n : Nat) : rawWeight n 2 ((0, 2),(1, 1),(2, 0),0) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((0, 2),(1, 1),(2, 0),0)).1 0=1 := by decide
  have h1 : finOut (rawSet ((0, 2),(1, 1),(2, 0),0)).1 1=1 := by decide
  have h2 : finOut (rawSet ((0, 2),(1, 1),(2, 0),0)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_12 (n : Nat) : rawWeight n 2 ((1, 0),(1, 1),(2, 1),2) = ((1)*((n:ℚ)⁻¹)^0 + (-1)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*(((n:ℚ)-1)*((n:ℚ)-2))*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 0),(1, 1),(2, 1),2)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 0),(1, 1),(2, 1),2)).1 1=2 := by decide
  have h2 : finOut (rawSet ((1, 0),(1, 1),(2, 1),2)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_13 (n : Nat) : rawWeight n 2 ((1, 0),(1, 1),(2, 2),1) = ((1)*((n:ℚ)⁻¹)^0)*((n:ℚ)-2)^2/((n:ℚ)^2*(1*(((n:ℚ)-1)*((n:ℚ)-2))*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 0),(1, 1),(2, 2),1)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 0),(1, 1),(2, 2),1)).1 1=2 := by decide
  have h2 : finOut (rawSet ((1, 0),(1, 1),(2, 2),1)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
theorem term_2_14 (n : Nat) : rawWeight n 2 ((1, 0),(1, 2),(2, 1),1) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-2)^2/((n:ℚ)^2*(1*(((n:ℚ)-1)*((n:ℚ)-2))*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 0),(1, 2),(2, 1),1)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 0),(1, 2),(2, 1),1)).1 1=2 := by decide
  have h2 : finOut (rawSet ((1, 0),(1, 2),(2, 1),1)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_15 (n : Nat) : rawWeight n 2 ((1, 0),(2, 1),(2, 2),2) = ((1)*((n:ℚ)⁻¹)^0 + (-1)*((n:ℚ)⁻¹)^1)*((n:ℚ)-2)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*(((n:ℚ)-1)*((n:ℚ)-2)))) := by
  have h0 : finOut (rawSet ((1, 0),(2, 1),(2, 2),2)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 0),(2, 1),(2, 2),2)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 0),(2, 1),(2, 2),2)).1 2=2 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_16 (n : Nat) : rawWeight n 2 ((1, 1),(1, 2),(2, 0),1) = ((1)*((n:ℚ)⁻¹)^0 + (-1)*((n:ℚ)⁻¹)^1)*((n:ℚ)-2)^2/((n:ℚ)^2*(1*(((n:ℚ)-1)*((n:ℚ)-2))*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 1),(1, 2),(2, 0),1)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 1),(1, 2),(2, 0),1)).1 1=2 := by decide
  have h2 : finOut (rawSet ((1, 1),(1, 2),(2, 0),1)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_17 (n : Nat) : rawWeight n 2 ((1, 1),(1, 2),(2, 1),0) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-0)^2/((n:ℚ)^2*(1*(((n:ℚ)-1)*((n:ℚ)-2))*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 1),(1, 2),(2, 1),0)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 1),(1, 2),(2, 1),0)).1 1=2 := by decide
  have h2 : finOut (rawSet ((1, 1),(1, 2),(2, 1),0)).1 2=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_18 (n : Nat) : rawWeight n 2 ((1, 1),(2, 0),(2, 2),2) = ((1)*((n:ℚ)⁻¹)^0)*((n:ℚ)-2)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*(((n:ℚ)-1)*((n:ℚ)-2)))) := by
  have h0 : finOut (rawSet ((1, 1),(2, 0),(2, 2),2)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 1),(2, 0),(2, 2),2)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 1),(2, 0),(2, 2),2)).1 2=2 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
theorem term_2_19 (n : Nat) : rawWeight n 2 ((1, 2),(2, 0),(2, 1),2) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-2)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*(((n:ℚ)-1)*((n:ℚ)-2)))) := by
  have h0 : finOut (rawSet ((1, 2),(2, 0),(2, 1),2)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 2),(2, 0),(2, 1),2)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 2),(2, 0),(2, 1),2)).1 2=2 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_20 (n : Nat) : rawWeight n 2 ((1, 2),(2, 0),(2, 2),1) = ((1)*((n:ℚ)⁻¹)^0 + (-1)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*(((n:ℚ)-1)*((n:ℚ)-2)))) := by
  have h0 : finOut (rawSet ((1, 2),(2, 0),(2, 2),1)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 2),(2, 0),(2, 2),1)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 2),(2, 0),(2, 2),1)).1 2=2 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_2_21 (n : Nat) : rawWeight n 2 ((1, 2),(2, 1),(2, 2),0) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-0)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*(((n:ℚ)-1)*((n:ℚ)-2)))) := by
  have h0 : finOut (rawSet ((1, 2),(2, 1),(2, 2),0)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 2),(2, 1),(2, 2),0)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 2),(2, 1),(2, 2),0)).1 2=2 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_0 (n : Nat) : rawWeight n 3 ((1, 0),(2, 1),(3, 2),3) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1 + (1)*((n:ℚ)⁻¹)^2)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 0),(2, 1),(3, 2),3)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 0),(2, 1),(3, 2),3)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 0),(2, 1),(3, 2),3)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 0),(2, 1),(3, 2),3)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_1 (n : Nat) : rawWeight n 3 ((1, 0),(2, 1),(3, 3),2) = ((1)*((n:ℚ)⁻¹)^0 + (-1)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 0),(2, 1),(3, 3),2)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 0),(2, 1),(3, 3),2)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 0),(2, 1),(3, 3),2)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 0),(2, 1),(3, 3),2)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_2 (n : Nat) : rawWeight n 3 ((1, 0),(2, 2),(3, 1),3) = ((1)*((n:ℚ)⁻¹)^0 + (-1)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 0),(2, 2),(3, 1),3)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 0),(2, 2),(3, 1),3)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 0),(2, 2),(3, 1),3)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 0),(2, 2),(3, 1),3)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_3 (n : Nat) : rawWeight n 3 ((1, 0),(2, 2),(3, 3),1) = ((1)*((n:ℚ)⁻¹)^0)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 0),(2, 2),(3, 3),1)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 0),(2, 2),(3, 3),1)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 0),(2, 2),(3, 3),1)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 0),(2, 2),(3, 3),1)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
theorem term_3_4 (n : Nat) : rawWeight n 3 ((1, 0),(2, 3),(3, 1),2) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1 + (1)*((n:ℚ)⁻¹)^2)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 0),(2, 3),(3, 1),2)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 0),(2, 3),(3, 1),2)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 0),(2, 3),(3, 1),2)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 0),(2, 3),(3, 1),2)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_5 (n : Nat) : rawWeight n 3 ((1, 0),(2, 3),(3, 2),1) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 0),(2, 3),(3, 2),1)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 0),(2, 3),(3, 2),1)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 0),(2, 3),(3, 2),1)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 0),(2, 3),(3, 2),1)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_6 (n : Nat) : rawWeight n 3 ((1, 1),(2, 0),(3, 2),3) = ((1)*((n:ℚ)⁻¹)^0 + (-1)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 1),(2, 0),(3, 2),3)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 1),(2, 0),(3, 2),3)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 1),(2, 0),(3, 2),3)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 1),(2, 0),(3, 2),3)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_7 (n : Nat) : rawWeight n 3 ((1, 1),(2, 0),(3, 3),2) = ((1)*((n:ℚ)⁻¹)^0)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 1),(2, 0),(3, 3),2)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 1),(2, 0),(3, 3),2)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 1),(2, 0),(3, 3),2)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 1),(2, 0),(3, 3),2)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
theorem term_3_8 (n : Nat) : rawWeight n 3 ((1, 1),(2, 2),(3, 0),3) = ((1)*((n:ℚ)⁻¹)^0)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 1),(2, 2),(3, 0),3)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 1),(2, 2),(3, 0),3)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 1),(2, 2),(3, 0),3)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 1),(2, 2),(3, 0),3)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
theorem term_3_9 (n : Nat) : rawWeight n 3 ((1, 1),(2, 2),(3, 3),0) = ((1)*((n:ℚ)⁻¹)^0)*((n:ℚ)-0)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 1),(2, 2),(3, 3),0)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 1),(2, 2),(3, 3),0)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 1),(2, 2),(3, 3),0)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 1),(2, 2),(3, 3),0)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
theorem term_3_10 (n : Nat) : rawWeight n 3 ((1, 1),(2, 3),(3, 0),2) = ((1)*((n:ℚ)⁻¹)^0 + (-1)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 1),(2, 3),(3, 0),2)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 1),(2, 3),(3, 0),2)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 1),(2, 3),(3, 0),2)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 1),(2, 3),(3, 0),2)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_11 (n : Nat) : rawWeight n 3 ((1, 1),(2, 3),(3, 2),0) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-0)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 1),(2, 3),(3, 2),0)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 1),(2, 3),(3, 2),0)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 1),(2, 3),(3, 2),0)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 1),(2, 3),(3, 2),0)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_12 (n : Nat) : rawWeight n 3 ((1, 2),(2, 0),(3, 1),3) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1 + (1)*((n:ℚ)⁻¹)^2)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 2),(2, 0),(3, 1),3)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 2),(2, 0),(3, 1),3)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 2),(2, 0),(3, 1),3)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 2),(2, 0),(3, 1),3)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_13 (n : Nat) : rawWeight n 3 ((1, 2),(2, 0),(3, 3),1) = ((1)*((n:ℚ)⁻¹)^0 + (-1)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 2),(2, 0),(3, 3),1)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 2),(2, 0),(3, 3),1)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 2),(2, 0),(3, 3),1)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 2),(2, 0),(3, 3),1)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_14 (n : Nat) : rawWeight n 3 ((1, 2),(2, 1),(3, 0),3) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 2),(2, 1),(3, 0),3)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 2),(2, 1),(3, 0),3)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 2),(2, 1),(3, 0),3)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 2),(2, 1),(3, 0),3)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_15 (n : Nat) : rawWeight n 3 ((1, 2),(2, 1),(3, 3),0) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-0)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 2),(2, 1),(3, 3),0)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 2),(2, 1),(3, 3),0)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 2),(2, 1),(3, 3),0)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 2),(2, 1),(3, 3),0)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_16 (n : Nat) : rawWeight n 3 ((1, 2),(2, 3),(3, 0),1) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1 + (1)*((n:ℚ)⁻¹)^2)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 2),(2, 3),(3, 0),1)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 2),(2, 3),(3, 0),1)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 2),(2, 3),(3, 0),1)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 2),(2, 3),(3, 0),1)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_17 (n : Nat) : rawWeight n 3 ((1, 2),(2, 3),(3, 1),0) = ((1)*((n:ℚ)⁻¹)^0 + (-3)*((n:ℚ)⁻¹)^1 + (3)*((n:ℚ)⁻¹)^2)*((n:ℚ)-0)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 2),(2, 3),(3, 1),0)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 2),(2, 3),(3, 1),0)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 2),(2, 3),(3, 1),0)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 2),(2, 3),(3, 1),0)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_18 (n : Nat) : rawWeight n 3 ((1, 3),(2, 0),(3, 1),2) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 3),(2, 0),(3, 1),2)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 3),(2, 0),(3, 1),2)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 3),(2, 0),(3, 1),2)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 3),(2, 0),(3, 1),2)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_19 (n : Nat) : rawWeight n 3 ((1, 3),(2, 0),(3, 2),1) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1 + (1)*((n:ℚ)⁻¹)^2)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 3),(2, 0),(3, 2),1)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 3),(2, 0),(3, 2),1)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 3),(2, 0),(3, 2),1)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 3),(2, 0),(3, 2),1)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_20 (n : Nat) : rawWeight n 3 ((1, 3),(2, 1),(3, 0),2) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1 + (1)*((n:ℚ)⁻¹)^2)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 3),(2, 1),(3, 0),2)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 3),(2, 1),(3, 0),2)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 3),(2, 1),(3, 0),2)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 3),(2, 1),(3, 0),2)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_21 (n : Nat) : rawWeight n 3 ((1, 3),(2, 1),(3, 2),0) = ((1)*((n:ℚ)⁻¹)^0 + (-3)*((n:ℚ)⁻¹)^1 + (3)*((n:ℚ)⁻¹)^2)*((n:ℚ)-0)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 3),(2, 1),(3, 2),0)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 3),(2, 1),(3, 2),0)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 3),(2, 1),(3, 2),0)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 3),(2, 1),(3, 2),0)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_22 (n : Nat) : rawWeight n 3 ((1, 3),(2, 2),(3, 0),1) = ((1)*((n:ℚ)⁻¹)^0 + (-1)*((n:ℚ)⁻¹)^1)*((n:ℚ)-1)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 3),(2, 2),(3, 0),1)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 3),(2, 2),(3, 0),1)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 3),(2, 2),(3, 0),1)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 3),(2, 2),(3, 0),1)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem term_3_23 (n : Nat) : rawWeight n 3 ((1, 3),(2, 2),(3, 1),0) = ((1)*((n:ℚ)⁻¹)^0 + (-2)*((n:ℚ)⁻¹)^1)*((n:ℚ)-0)^2/((n:ℚ)^2*(1*((n:ℚ)-1)*((n:ℚ)-1)*((n:ℚ)-1))) := by
  have h0 : finOut (rawSet ((1, 3),(2, 2),(3, 1),0)).1 0=0 := by decide
  have h1 : finOut (rawSet ((1, 3),(2, 2),(3, 1),0)).1 1=1 := by decide
  have h2 : finOut (rawSet ((1, 3),(2, 2),(3, 1),0)).1 2=1 := by decide
  have h3 : finOut (rawSet ((1, 3),(2, 2),(3, 1),0)).1 3=1 := by decide
  rw [rawWeight]
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,h0,h1,h2,h3,dropFactor]
  norm_num [rawDet,rawK]
  all_goals ring
theorem rank_0 (n : Nat) (_hn : 3≤n) : totalPattern n (standardSupport 0) = 0 := by
  rw [totalPattern_rawList n 0 (by decide),List.sum_toFinset _ ((raw_unique 0 (by decide)).of_map rawSet)]
  simp only [rawList,cases0,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
theorem rank_1 (n : Nat) (hn : 3≤n) : totalPattern n (standardSupport 1) = (3*(n:ℚ)-5)/((n:ℚ)^3*((n:ℚ)-1)) := by
  rw [totalPattern_rawList n 1 (by decide),List.sum_toFinset _ ((raw_unique 1 (by decide)).of_map rawSet)]
  simp only [rawList,cases1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,term_1_0,term_1_1,term_1_2]
  have h0 : (n:ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  have h1 : (n:ℚ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n≠1))
  have h2 : (n:ℚ)-2≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n≠2))
  field_simp
  ring
theorem rank_2 (n : Nat) (hn : 3≤n) : totalPattern n (standardSupport 2) = 2*(11*(n:ℚ)^4-47*(n:ℚ)^3+69*(n:ℚ)^2-40*(n:ℚ)+6)/((n:ℚ)^4*((n:ℚ)-2)*((n:ℚ)-1)^2) := by
  rw [totalPattern_rawList n 2 (by decide),List.sum_toFinset _ ((raw_unique 2 (by decide)).of_map rawSet)]
  simp only [rawList,cases2,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,term_2_0,term_2_1,term_2_2,term_2_3,term_2_4,term_2_5,term_2_6,term_2_7,term_2_8,term_2_9,term_2_10,term_2_11,term_2_12,term_2_13,term_2_14,term_2_15,term_2_16,term_2_17,term_2_18,term_2_19,term_2_20,term_2_21]
  have h0 : (n:ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  have h1 : (n:ℚ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n≠1))
  have h2 : (n:ℚ)-2≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n≠2))
  field_simp
  ring
theorem rank_3 (n : Nat) (hn : 3≤n) : totalPattern n (standardSupport 3) = 6*(2*(n:ℚ)-1)^2/((n:ℚ)^4*((n:ℚ)-1)) := by
  rw [totalPattern_rawList n 3 (by decide),List.sum_toFinset _ ((raw_unique 3 (by decide)).of_map rawSet)]
  simp only [rawList,cases3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,term_3_0,term_3_1,term_3_2,term_3_3,term_3_4,term_3_5,term_3_6,term_3_7,term_3_8,term_3_9,term_3_10,term_3_11,term_3_12,term_3_13,term_3_14,term_3_15,term_3_16,term_3_17,term_3_18,term_3_19,term_3_20,term_3_21,term_3_22,term_3_23]
  have h0 : (n:ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  have h1 : (n:ℚ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n≠1))
  have h2 : (n:ℚ)-2≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n≠2))
  field_simp
  ring
#print axioms rank_0
#print axioms rank_1
#print axioms rank_2
#print axioms rank_3
end A396659Counting
