import MissingMatrix
import Mathlib.Data.Matrix.Notation
set_option warningAsError true
namespace A396659Counting
open Matrix
theorem shape_det_1 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (0:Nat) ![(0, 0), (1, 1), (2, 2)]).det = 1 := by
  have e0 : (![(0, 0), (1, 1), (2, 2)] : Fin 3 → Nat×Nat) 0 = (0, 0) := rfl
  have e1 : (![(0, 0), (1, 1), (2, 2)] : Fin 3 → Nat×Nat) 1 = (1, 1) := rfl
  have e2 : (![(0, 0), (1, 1), (2, 2)] : Fin 3 → Nat×Nat) 2 = (2, 2) := rfl
  have h00 : kernel3 (0:Nat) ![(0, 0), (1, 1), (2, 2)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (0:Nat) ![(0, 0), (1, 1), (2, 2)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (0:Nat) ![(0, 0), (1, 1), (2, 2)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (0:Nat) ![(0, 0), (1, 1), (2, 2)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (0:Nat) ![(0, 0), (1, 1), (2, 2)] 1 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (0:Nat) ![(0, 0), (1, 1), (2, 2)] 1 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (0:Nat) ![(0, 0), (1, 1), (2, 2)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (0:Nat) ![(0, 0), (1, 1), (2, 2)] 2 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (0:Nat) ![(0, 0), (1, 1), (2, 2)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_2 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (0:Nat) ![(1, 1), (2, 2), (3, 3)]).det = 1 := by
  have e0 : (![(1, 1), (2, 2), (3, 3)] : Fin 3 → Nat×Nat) 0 = (1, 1) := rfl
  have e1 : (![(1, 1), (2, 2), (3, 3)] : Fin 3 → Nat×Nat) 1 = (2, 2) := rfl
  have e2 : (![(1, 1), (2, 2), (3, 3)] : Fin 3 → Nat×Nat) 2 = (3, 3) := rfl
  have h00 : kernel3 (0:Nat) ![(1, 1), (2, 2), (3, 3)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (0:Nat) ![(1, 1), (2, 2), (3, 3)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (0:Nat) ![(1, 1), (2, 2), (3, 3)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (0:Nat) ![(1, 1), (2, 2), (3, 3)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (0:Nat) ![(1, 1), (2, 2), (3, 3)] 1 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (0:Nat) ![(1, 1), (2, 2), (3, 3)] 1 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (0:Nat) ![(1, 1), (2, 2), (3, 3)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (0:Nat) ![(1, 1), (2, 2), (3, 3)] 2 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (0:Nat) ![(1, 1), (2, 2), (3, 3)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_3 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (0:Nat) ![(0, 0), (0, 1), (1, 0)]).det = 1 - 2*x := by
  have e0 : (![(0, 0), (0, 1), (1, 0)] : Fin 3 → Nat×Nat) 0 = (0, 0) := rfl
  have e1 : (![(0, 0), (0, 1), (1, 0)] : Fin 3 → Nat×Nat) 1 = (0, 1) := rfl
  have e2 : (![(0, 0), (0, 1), (1, 0)] : Fin 3 → Nat×Nat) 2 = (1, 0) := rfl
  have h00 : kernel3 (0:Nat) ![(0, 0), (0, 1), (1, 0)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (0:Nat) ![(0, 0), (0, 1), (1, 0)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (0:Nat) ![(0, 0), (0, 1), (1, 0)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (0:Nat) ![(0, 0), (0, 1), (1, 0)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (0:Nat) ![(0, 0), (0, 1), (1, 0)] 1 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (0:Nat) ![(0, 0), (0, 1), (1, 0)] 1 2 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (0:Nat) ![(0, 0), (0, 1), (1, 0)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (0:Nat) ![(0, 0), (0, 1), (1, 0)] 2 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (0:Nat) ![(0, 0), (0, 1), (1, 0)] 2 2 = (2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_4 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (0:Nat) ![(0, 1), (1, 0), (1, 1)]).det = 1 - 2*x := by
  have e0 : (![(0, 1), (1, 0), (1, 1)] : Fin 3 → Nat×Nat) 0 = (0, 1) := rfl
  have e1 : (![(0, 1), (1, 0), (1, 1)] : Fin 3 → Nat×Nat) 1 = (1, 0) := rfl
  have e2 : (![(0, 1), (1, 0), (1, 1)] : Fin 3 → Nat×Nat) 2 = (1, 1) := rfl
  have h00 : kernel3 (0:Nat) ![(0, 1), (1, 0), (1, 1)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (0:Nat) ![(0, 1), (1, 0), (1, 1)] 0 1 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (0:Nat) ![(0, 1), (1, 0), (1, 1)] 0 2 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (0:Nat) ![(0, 1), (1, 0), (1, 1)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (0:Nat) ![(0, 1), (1, 0), (1, 1)] 1 1 = (2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (0:Nat) ![(0, 1), (1, 0), (1, 1)] 1 2 = (2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (0:Nat) ![(0, 1), (1, 0), (1, 1)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (0:Nat) ![(0, 1), (1, 0), (1, 1)] 2 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (0:Nat) ![(0, 1), (1, 0), (1, 1)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_5 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (0:Nat) ![(0, 1), (1, 0), (2, 2)]).det = 1 - 2*x := by
  have e0 : (![(0, 1), (1, 0), (2, 2)] : Fin 3 → Nat×Nat) 0 = (0, 1) := rfl
  have e1 : (![(0, 1), (1, 0), (2, 2)] : Fin 3 → Nat×Nat) 1 = (1, 0) := rfl
  have e2 : (![(0, 1), (1, 0), (2, 2)] : Fin 3 → Nat×Nat) 2 = (2, 2) := rfl
  have h00 : kernel3 (0:Nat) ![(0, 1), (1, 0), (2, 2)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (0:Nat) ![(0, 1), (1, 0), (2, 2)] 0 1 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (0:Nat) ![(0, 1), (1, 0), (2, 2)] 0 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (0:Nat) ![(0, 1), (1, 0), (2, 2)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (0:Nat) ![(0, 1), (1, 0), (2, 2)] 1 1 = (2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (0:Nat) ![(0, 1), (1, 0), (2, 2)] 1 2 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (0:Nat) ![(0, 1), (1, 0), (2, 2)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (0:Nat) ![(0, 1), (1, 0), (2, 2)] 2 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (0:Nat) ![(0, 1), (1, 0), (2, 2)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_6 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (0:Nat) ![(0, 0), (1, 2), (2, 1)]).det = 1 - 2*x := by
  have e0 : (![(0, 0), (1, 2), (2, 1)] : Fin 3 → Nat×Nat) 0 = (0, 0) := rfl
  have e1 : (![(0, 0), (1, 2), (2, 1)] : Fin 3 → Nat×Nat) 1 = (1, 2) := rfl
  have e2 : (![(0, 0), (1, 2), (2, 1)] : Fin 3 → Nat×Nat) 2 = (2, 1) := rfl
  have h00 : kernel3 (0:Nat) ![(0, 0), (1, 2), (2, 1)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (0:Nat) ![(0, 0), (1, 2), (2, 1)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (0:Nat) ![(0, 0), (1, 2), (2, 1)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (0:Nat) ![(0, 0), (1, 2), (2, 1)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (0:Nat) ![(0, 0), (1, 2), (2, 1)] 1 1 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (0:Nat) ![(0, 0), (1, 2), (2, 1)] 1 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (0:Nat) ![(0, 0), (1, 2), (2, 1)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (0:Nat) ![(0, 0), (1, 2), (2, 1)] 2 1 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (0:Nat) ![(0, 0), (1, 2), (2, 1)] 2 2 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_7 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (0:Nat) ![(1, 1), (1, 2), (2, 1)]).det = 1 - 2*x := by
  have e0 : (![(1, 1), (1, 2), (2, 1)] : Fin 3 → Nat×Nat) 0 = (1, 1) := rfl
  have e1 : (![(1, 1), (1, 2), (2, 1)] : Fin 3 → Nat×Nat) 1 = (1, 2) := rfl
  have e2 : (![(1, 1), (1, 2), (2, 1)] : Fin 3 → Nat×Nat) 2 = (2, 1) := rfl
  have h00 : kernel3 (0:Nat) ![(1, 1), (1, 2), (2, 1)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (0:Nat) ![(1, 1), (1, 2), (2, 1)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (0:Nat) ![(1, 1), (1, 2), (2, 1)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (0:Nat) ![(1, 1), (1, 2), (2, 1)] 1 0 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (0:Nat) ![(1, 1), (1, 2), (2, 1)] 1 1 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (0:Nat) ![(1, 1), (1, 2), (2, 1)] 1 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (0:Nat) ![(1, 1), (1, 2), (2, 1)] 2 0 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (0:Nat) ![(1, 1), (1, 2), (2, 1)] 2 1 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (0:Nat) ![(1, 1), (1, 2), (2, 1)] 2 2 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_8 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (0:Nat) ![(1, 1), (2, 3), (3, 2)]).det = 1 - 2*x := by
  have e0 : (![(1, 1), (2, 3), (3, 2)] : Fin 3 → Nat×Nat) 0 = (1, 1) := rfl
  have e1 : (![(1, 1), (2, 3), (3, 2)] : Fin 3 → Nat×Nat) 1 = (2, 3) := rfl
  have e2 : (![(1, 1), (2, 3), (3, 2)] : Fin 3 → Nat×Nat) 2 = (3, 2) := rfl
  have h00 : kernel3 (0:Nat) ![(1, 1), (2, 3), (3, 2)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (0:Nat) ![(1, 1), (2, 3), (3, 2)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (0:Nat) ![(1, 1), (2, 3), (3, 2)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (0:Nat) ![(1, 1), (2, 3), (3, 2)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (0:Nat) ![(1, 1), (2, 3), (3, 2)] 1 1 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (0:Nat) ![(1, 1), (2, 3), (3, 2)] 1 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (0:Nat) ![(1, 1), (2, 3), (3, 2)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (0:Nat) ![(1, 1), (2, 3), (3, 2)] 2 1 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (0:Nat) ![(1, 1), (2, 3), (3, 2)] 2 2 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_9 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (0:Nat) ![(0, 1), (1, 2), (2, 0)]).det = 3*x^2 - 3*x + 1 := by
  have e0 : (![(0, 1), (1, 2), (2, 0)] : Fin 3 → Nat×Nat) 0 = (0, 1) := rfl
  have e1 : (![(0, 1), (1, 2), (2, 0)] : Fin 3 → Nat×Nat) 1 = (1, 2) := rfl
  have e2 : (![(0, 1), (1, 2), (2, 0)] : Fin 3 → Nat×Nat) 2 = (2, 0) := rfl
  have h00 : kernel3 (0:Nat) ![(0, 1), (1, 2), (2, 0)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (0:Nat) ![(0, 1), (1, 2), (2, 0)] 0 1 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (0:Nat) ![(0, 1), (1, 2), (2, 0)] 0 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (0:Nat) ![(0, 1), (1, 2), (2, 0)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (0:Nat) ![(0, 1), (1, 2), (2, 0)] 1 1 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (0:Nat) ![(0, 1), (1, 2), (2, 0)] 1 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (0:Nat) ![(0, 1), (1, 2), (2, 0)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (0:Nat) ![(0, 1), (1, 2), (2, 0)] 2 1 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (0:Nat) ![(0, 1), (1, 2), (2, 0)] 2 2 = (2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_10 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (0:Nat) ![(1, 2), (2, 3), (3, 1)]).det = 3*x^2 - 3*x + 1 := by
  have e0 : (![(1, 2), (2, 3), (3, 1)] : Fin 3 → Nat×Nat) 0 = (1, 2) := rfl
  have e1 : (![(1, 2), (2, 3), (3, 1)] : Fin 3 → Nat×Nat) 1 = (2, 3) := rfl
  have e2 : (![(1, 2), (2, 3), (3, 1)] : Fin 3 → Nat×Nat) 2 = (3, 1) := rfl
  have h00 : kernel3 (0:Nat) ![(1, 2), (2, 3), (3, 1)] 0 0 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (0:Nat) ![(1, 2), (2, 3), (3, 1)] 0 1 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (0:Nat) ![(1, 2), (2, 3), (3, 1)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (0:Nat) ![(1, 2), (2, 3), (3, 1)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (0:Nat) ![(1, 2), (2, 3), (3, 1)] 1 1 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (0:Nat) ![(1, 2), (2, 3), (3, 1)] 1 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (0:Nat) ![(1, 2), (2, 3), (3, 1)] 2 0 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (0:Nat) ![(1, 2), (2, 3), (3, 1)] 2 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (0:Nat) ![(1, 2), (2, 3), (3, 1)] 2 2 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_11 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (3:Nat) ![(1, 0), (2, 1), (3, 2)]).det = (x - 1)^2 := by
  have e0 : (![(1, 0), (2, 1), (3, 2)] : Fin 3 → Nat×Nat) 0 = (1, 0) := rfl
  have e1 : (![(1, 0), (2, 1), (3, 2)] : Fin 3 → Nat×Nat) 1 = (2, 1) := rfl
  have e2 : (![(1, 0), (2, 1), (3, 2)] : Fin 3 → Nat×Nat) 2 = (3, 2) := rfl
  have h00 : kernel3 (3:Nat) ![(1, 0), (2, 1), (3, 2)] 0 0 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (3:Nat) ![(1, 0), (2, 1), (3, 2)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (3:Nat) ![(1, 0), (2, 1), (3, 2)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (3:Nat) ![(1, 0), (2, 1), (3, 2)] 1 0 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (3:Nat) ![(1, 0), (2, 1), (3, 2)] 1 1 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (3:Nat) ![(1, 0), (2, 1), (3, 2)] 1 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (3:Nat) ![(1, 0), (2, 1), (3, 2)] 2 0 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (3:Nat) ![(1, 0), (2, 1), (3, 2)] 2 1 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (3:Nat) ![(1, 0), (2, 1), (3, 2)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_12 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (2:Nat) ![(0, 0), (1, 0), (2, 1)]).det = 1 - x := by
  have e0 : (![(0, 0), (1, 0), (2, 1)] : Fin 3 → Nat×Nat) 0 = (0, 0) := rfl
  have e1 : (![(0, 0), (1, 0), (2, 1)] : Fin 3 → Nat×Nat) 1 = (1, 0) := rfl
  have e2 : (![(0, 0), (1, 0), (2, 1)] : Fin 3 → Nat×Nat) 2 = (2, 1) := rfl
  have h00 : kernel3 (2:Nat) ![(0, 0), (1, 0), (2, 1)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (2:Nat) ![(0, 0), (1, 0), (2, 1)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (2:Nat) ![(0, 0), (1, 0), (2, 1)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (2:Nat) ![(0, 0), (1, 0), (2, 1)] 1 0 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (2:Nat) ![(0, 0), (1, 0), (2, 1)] 1 1 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (2:Nat) ![(0, 0), (1, 0), (2, 1)] 1 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (2:Nat) ![(0, 0), (1, 0), (2, 1)] 2 0 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (2:Nat) ![(0, 0), (1, 0), (2, 1)] 2 1 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (2:Nat) ![(0, 0), (1, 0), (2, 1)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_13 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (2:Nat) ![(1, 0), (1, 1), (2, 1)]).det = 1 - x := by
  have e0 : (![(1, 0), (1, 1), (2, 1)] : Fin 3 → Nat×Nat) 0 = (1, 0) := rfl
  have e1 : (![(1, 0), (1, 1), (2, 1)] : Fin 3 → Nat×Nat) 1 = (1, 1) := rfl
  have e2 : (![(1, 0), (1, 1), (2, 1)] : Fin 3 → Nat×Nat) 2 = (2, 1) := rfl
  have h00 : kernel3 (2:Nat) ![(1, 0), (1, 1), (2, 1)] 0 0 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (2:Nat) ![(1, 0), (1, 1), (2, 1)] 0 1 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (2:Nat) ![(1, 0), (1, 1), (2, 1)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (2:Nat) ![(1, 0), (1, 1), (2, 1)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (2:Nat) ![(1, 0), (1, 1), (2, 1)] 1 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (2:Nat) ![(1, 0), (1, 1), (2, 1)] 1 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (2:Nat) ![(1, 0), (1, 1), (2, 1)] 2 0 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (2:Nat) ![(1, 0), (1, 1), (2, 1)] 2 1 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (2:Nat) ![(1, 0), (1, 1), (2, 1)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_14 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (2:Nat) ![(1, 0), (2, 1), (2, 2)]).det = 1 - x := by
  have e0 : (![(1, 0), (2, 1), (2, 2)] : Fin 3 → Nat×Nat) 0 = (1, 0) := rfl
  have e1 : (![(1, 0), (2, 1), (2, 2)] : Fin 3 → Nat×Nat) 1 = (2, 1) := rfl
  have e2 : (![(1, 0), (2, 1), (2, 2)] : Fin 3 → Nat×Nat) 2 = (2, 2) := rfl
  have h00 : kernel3 (2:Nat) ![(1, 0), (2, 1), (2, 2)] 0 0 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (2:Nat) ![(1, 0), (2, 1), (2, 2)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (2:Nat) ![(1, 0), (2, 1), (2, 2)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (2:Nat) ![(1, 0), (2, 1), (2, 2)] 1 0 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (2:Nat) ![(1, 0), (2, 1), (2, 2)] 1 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (2:Nat) ![(1, 0), (2, 1), (2, 2)] 1 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (2:Nat) ![(1, 0), (2, 1), (2, 2)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (2:Nat) ![(1, 0), (2, 1), (2, 2)] 2 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (2:Nat) ![(1, 0), (2, 1), (2, 2)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_15 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (2:Nat) ![(1, 0), (2, 1), (3, 3)]).det = 1 - x := by
  have e0 : (![(1, 0), (2, 1), (3, 3)] : Fin 3 → Nat×Nat) 0 = (1, 0) := rfl
  have e1 : (![(1, 0), (2, 1), (3, 3)] : Fin 3 → Nat×Nat) 1 = (2, 1) := rfl
  have e2 : (![(1, 0), (2, 1), (3, 3)] : Fin 3 → Nat×Nat) 2 = (3, 3) := rfl
  have h00 : kernel3 (2:Nat) ![(1, 0), (2, 1), (3, 3)] 0 0 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (2:Nat) ![(1, 0), (2, 1), (3, 3)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (2:Nat) ![(1, 0), (2, 1), (3, 3)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (2:Nat) ![(1, 0), (2, 1), (3, 3)] 1 0 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (2:Nat) ![(1, 0), (2, 1), (3, 3)] 1 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (2:Nat) ![(1, 0), (2, 1), (3, 3)] 1 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (2:Nat) ![(1, 0), (2, 1), (3, 3)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (2:Nat) ![(1, 0), (2, 1), (3, 3)] 2 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (2:Nat) ![(1, 0), (2, 1), (3, 3)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_16 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (1:Nat) ![(0, 0), (1, 0), (1, 1)]).det = 1 := by
  have e0 : (![(0, 0), (1, 0), (1, 1)] : Fin 3 → Nat×Nat) 0 = (0, 0) := rfl
  have e1 : (![(0, 0), (1, 0), (1, 1)] : Fin 3 → Nat×Nat) 1 = (1, 0) := rfl
  have e2 : (![(0, 0), (1, 0), (1, 1)] : Fin 3 → Nat×Nat) 2 = (1, 1) := rfl
  have h00 : kernel3 (1:Nat) ![(0, 0), (1, 0), (1, 1)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (1:Nat) ![(0, 0), (1, 0), (1, 1)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (1:Nat) ![(0, 0), (1, 0), (1, 1)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (1:Nat) ![(0, 0), (1, 0), (1, 1)] 1 0 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (1:Nat) ![(0, 0), (1, 0), (1, 1)] 1 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (1:Nat) ![(0, 0), (1, 0), (1, 1)] 1 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (1:Nat) ![(0, 0), (1, 0), (1, 1)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (1:Nat) ![(0, 0), (1, 0), (1, 1)] 2 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (1:Nat) ![(0, 0), (1, 0), (1, 1)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_17 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (1:Nat) ![(0, 0), (1, 0), (2, 2)]).det = 1 := by
  have e0 : (![(0, 0), (1, 0), (2, 2)] : Fin 3 → Nat×Nat) 0 = (0, 0) := rfl
  have e1 : (![(0, 0), (1, 0), (2, 2)] : Fin 3 → Nat×Nat) 1 = (1, 0) := rfl
  have e2 : (![(0, 0), (1, 0), (2, 2)] : Fin 3 → Nat×Nat) 2 = (2, 2) := rfl
  have h00 : kernel3 (1:Nat) ![(0, 0), (1, 0), (2, 2)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (1:Nat) ![(0, 0), (1, 0), (2, 2)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (1:Nat) ![(0, 0), (1, 0), (2, 2)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (1:Nat) ![(0, 0), (1, 0), (2, 2)] 1 0 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (1:Nat) ![(0, 0), (1, 0), (2, 2)] 1 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (1:Nat) ![(0, 0), (1, 0), (2, 2)] 1 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (1:Nat) ![(0, 0), (1, 0), (2, 2)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (1:Nat) ![(0, 0), (1, 0), (2, 2)] 2 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (1:Nat) ![(0, 0), (1, 0), (2, 2)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_18 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (1:Nat) ![(1, 0), (1, 1), (2, 2)]).det = 1 := by
  have e0 : (![(1, 0), (1, 1), (2, 2)] : Fin 3 → Nat×Nat) 0 = (1, 0) := rfl
  have e1 : (![(1, 0), (1, 1), (2, 2)] : Fin 3 → Nat×Nat) 1 = (1, 1) := rfl
  have e2 : (![(1, 0), (1, 1), (2, 2)] : Fin 3 → Nat×Nat) 2 = (2, 2) := rfl
  have h00 : kernel3 (1:Nat) ![(1, 0), (1, 1), (2, 2)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (1:Nat) ![(1, 0), (1, 1), (2, 2)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (1:Nat) ![(1, 0), (1, 1), (2, 2)] 0 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (1:Nat) ![(1, 0), (1, 1), (2, 2)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (1:Nat) ![(1, 0), (1, 1), (2, 2)] 1 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (1:Nat) ![(1, 0), (1, 1), (2, 2)] 1 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (1:Nat) ![(1, 0), (1, 1), (2, 2)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (1:Nat) ![(1, 0), (1, 1), (2, 2)] 2 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (1:Nat) ![(1, 0), (1, 1), (2, 2)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_19 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (1:Nat) ![(1, 0), (2, 2), (3, 3)]).det = 1 := by
  have e0 : (![(1, 0), (2, 2), (3, 3)] : Fin 3 → Nat×Nat) 0 = (1, 0) := rfl
  have e1 : (![(1, 0), (2, 2), (3, 3)] : Fin 3 → Nat×Nat) 1 = (2, 2) := rfl
  have e2 : (![(1, 0), (2, 2), (3, 3)] : Fin 3 → Nat×Nat) 2 = (3, 3) := rfl
  have h00 : kernel3 (1:Nat) ![(1, 0), (2, 2), (3, 3)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (1:Nat) ![(1, 0), (2, 2), (3, 3)] 0 1 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (1:Nat) ![(1, 0), (2, 2), (3, 3)] 0 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (1:Nat) ![(1, 0), (2, 2), (3, 3)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (1:Nat) ![(1, 0), (2, 2), (3, 3)] 1 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (1:Nat) ![(1, 0), (2, 2), (3, 3)] 1 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (1:Nat) ![(1, 0), (2, 2), (3, 3)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (1:Nat) ![(1, 0), (2, 2), (3, 3)] 2 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (1:Nat) ![(1, 0), (2, 2), (3, 3)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_20 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (2:Nat) ![(0, 1), (1, 0), (2, 0)]).det = 1 - 2*x := by
  have e0 : (![(0, 1), (1, 0), (2, 0)] : Fin 3 → Nat×Nat) 0 = (0, 1) := rfl
  have e1 : (![(0, 1), (1, 0), (2, 0)] : Fin 3 → Nat×Nat) 1 = (1, 0) := rfl
  have e2 : (![(0, 1), (1, 0), (2, 0)] : Fin 3 → Nat×Nat) 2 = (2, 0) := rfl
  have h00 : kernel3 (2:Nat) ![(0, 1), (1, 0), (2, 0)] 0 0 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (2:Nat) ![(0, 1), (1, 0), (2, 0)] 0 1 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (2:Nat) ![(0, 1), (1, 0), (2, 0)] 0 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (2:Nat) ![(0, 1), (1, 0), (2, 0)] 1 0 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (2:Nat) ![(0, 1), (1, 0), (2, 0)] 1 1 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (2:Nat) ![(0, 1), (1, 0), (2, 0)] 1 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (2:Nat) ![(0, 1), (1, 0), (2, 0)] 2 0 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (2:Nat) ![(0, 1), (1, 0), (2, 0)] 2 1 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (2:Nat) ![(0, 1), (1, 0), (2, 0)] 2 2 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_21 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (1:Nat) ![(1, 0), (1, 2), (2, 1)]).det = 1 - 2*x := by
  have e0 : (![(1, 0), (1, 2), (2, 1)] : Fin 3 → Nat×Nat) 0 = (1, 0) := rfl
  have e1 : (![(1, 0), (1, 2), (2, 1)] : Fin 3 → Nat×Nat) 1 = (1, 2) := rfl
  have e2 : (![(1, 0), (1, 2), (2, 1)] : Fin 3 → Nat×Nat) 2 = (2, 1) := rfl
  have h00 : kernel3 (1:Nat) ![(1, 0), (1, 2), (2, 1)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (1:Nat) ![(1, 0), (1, 2), (2, 1)] 0 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (1:Nat) ![(1, 0), (1, 2), (2, 1)] 0 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (1:Nat) ![(1, 0), (1, 2), (2, 1)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (1:Nat) ![(1, 0), (1, 2), (2, 1)] 1 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (1:Nat) ![(1, 0), (1, 2), (2, 1)] 1 2 = (-2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (1:Nat) ![(1, 0), (1, 2), (2, 1)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (1:Nat) ![(1, 0), (1, 2), (2, 1)] 2 1 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (1:Nat) ![(1, 0), (1, 2), (2, 1)] 2 2 = (2:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
theorem shape_det_22 (x : ℚ) : ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (1:Nat) ![(1, 0), (2, 3), (3, 2)]).det = 1 - 2*x := by
  have e0 : (![(1, 0), (2, 3), (3, 2)] : Fin 3 → Nat×Nat) 0 = (1, 0) := rfl
  have e1 : (![(1, 0), (2, 3), (3, 2)] : Fin 3 → Nat×Nat) 1 = (2, 3) := rfl
  have e2 : (![(1, 0), (2, 3), (3, 2)] : Fin 3 → Nat×Nat) 2 = (3, 2) := rfl
  have h00 : kernel3 (1:Nat) ![(1, 0), (2, 3), (3, 2)] 0 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h01 : kernel3 (1:Nat) ![(1, 0), (2, 3), (3, 2)] 0 1 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h02 : kernel3 (1:Nat) ![(1, 0), (2, 3), (3, 2)] 0 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h10 : kernel3 (1:Nat) ![(1, 0), (2, 3), (3, 2)] 1 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h11 : kernel3 (1:Nat) ![(1, 0), (2, 3), (3, 2)] 1 1 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h12 : kernel3 (1:Nat) ![(1, 0), (2, 3), (3, 2)] 1 2 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h20 : kernel3 (1:Nat) ![(1, 0), (2, 3), (3, 2)] 2 0 = (0:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h21 : kernel3 (1:Nat) ![(1, 0), (2, 3), (3, 2)] 2 1 = (-1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  have h22 : kernel3 (1:Nat) ![(1, 0), (2, 3), (3, 2)] 2 2 = (1:ℚ) := by simp only [kernel3, Matrix.of_apply,e0,e1,e2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 3)≠1), Matrix.one_apply_ne (by decide : (0:Fin 3)≠2), Matrix.one_apply_ne (by decide : (1:Fin 3)≠0), Matrix.one_apply_ne (by decide : (1:Fin 3)≠2), Matrix.one_apply_ne (by decide : (2:Fin 3)≠0), Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring
#print axioms shape_det_1
#print axioms shape_det_2
#print axioms shape_det_3
#print axioms shape_det_4
#print axioms shape_det_5
#print axioms shape_det_6
#print axioms shape_det_7
#print axioms shape_det_8
#print axioms shape_det_9
#print axioms shape_det_10
#print axioms shape_det_11
#print axioms shape_det_12
#print axioms shape_det_13
#print axioms shape_det_14
#print axioms shape_det_15
#print axioms shape_det_16
#print axioms shape_det_17
#print axioms shape_det_18
#print axioms shape_det_19
#print axioms shape_det_20
#print axioms shape_det_21
#print axioms shape_det_22
end A396659Counting
