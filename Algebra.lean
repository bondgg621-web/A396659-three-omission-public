import Lean
set_option warningAsError true
namespace A396659
-- Clearing n^4*(n-1) from the closed+open orbit sums yields this polynomial identity.
theorem numerator_identity (n : Int) :
    (n^4 - n^3 - 5*n^2 + 10*n - 6)*(n-1) +
    (3*n^5 - 15*n^4 + 29*n^3 - 28*n^2 + 16*n - 6) =
    (4*n^3 - 17*n^2 + 25*n - 13)*n^2 := by
  simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.pow_succ,
    Int.pow_zero, Int.one_mul, Int.mul_one, Int.mul_assoc]
  omega
#print axioms numerator_identity
end A396659
