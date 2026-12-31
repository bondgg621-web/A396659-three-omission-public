import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
namespace A396659Counting
open Matrix
open scoped BigOperators

variable {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]

def J : Matrix I I ℚ := Matrix.of fun _ _ => 1

omit [DecidableEq I] in
theorem J_sq : (J : Matrix I I ℚ)*J = (Fintype.card I : ℚ) • J := by
  ext i j
  simp [J,Matrix.mul_apply]

def base (n : ℚ) : Matrix I I ℚ := n • (1 : Matrix I I ℚ) - J

def baseInverse (n : ℚ) : Matrix I I ℚ := n⁻¹ • ((1 : Matrix I I ℚ) + J)

theorem base_mul_inverse (n : ℚ) (hn : n≠0) (hc : (Fintype.card I : ℚ)=n-1) :
    (base n : Matrix I I ℚ)*baseInverse n=1 := by
  rw [base,baseInverse,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,J_sq,hc]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,smul_eq_mul,J,Matrix.of_apply]
  field_simp
  ring

theorem base_det (n : ℚ) (hn : n≠0) : (base n : Matrix I I ℚ).det =
    n^(Fintype.card I)*(1-(Fintype.card I : ℚ)/n) := by
  have Hbase : (base n : Matrix I I ℚ)=n • (1-n⁻¹ • J) := by
    ext i j
    simp only [base,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,J,Matrix.of_apply]
    field_simp
    ring
  rw [Hbase,Matrix.det_smul]
  let U : Matrix I Unit ℚ := Matrix.of fun _ _ => n⁻¹
  let V : Matrix Unit I ℚ := Matrix.of fun _ _ => 1
  have hU : U*V=n⁻¹ • (J : Matrix I I ℚ) := by
    ext i j; simp [U,V,J,Matrix.mul_apply]
  rw [← hU,Matrix.det_one_sub_mul_comm]
  rw [Matrix.det_unique]
  simp [U,V,Matrix.mul_apply,Matrix.sub_apply,div_eq_mul_inv]

theorem lowrank_det (n : ℚ) (hn : n≠0) (hc : (Fintype.card I : ℚ)=n-1)
    (U : Matrix I H ℚ) (V : Matrix H I ℚ) :
    (base n-U*V).det=(base n : Matrix I I ℚ).det*((1 : Matrix H H ℚ) - V*(baseInverse n*U)).det := by
  have he : base n-U*V=(base n : Matrix I I ℚ)*(1-(baseInverse n*U)*V) := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,base_mul_inverse n hn hc,Matrix.one_mul]
  rw [he,Matrix.det_mul,Matrix.det_one_sub_mul_comm]

#print axioms base_mul_inverse
#print axioms base_det
#print axioms lowrank_det
end A396659Counting
