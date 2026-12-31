import Lean
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace A396659
-- Each literal term is its orbit contribution multiplied by the common denominator 6*n^4*(n-1)^2.
def row1 (n : Int) : Int := 3*n^2*(n - 2)*(n - 1)^2 -- C: loops, root present
def row2 (n : Int) : Int := n^4*(n - 3)*(n - 2) -- C: loops, root absent
def row3 (n : Int) : Int := 6*n*(n - 2)^2*(n - 1) -- C: 2cycle root, loop root
def row4 (n : Int) : Int := 6*n*(n - 1)^3 -- C: 2cycle root, loop other member
def row5 (n : Int) : Int := 6*n*(n - 2)^2*(n - 1)^2 -- C: 2cycle root, loop outside
def row6 (n : Int) : Int := 3*n*(n - 2)^2*(n - 1)^2 -- C: 2cycle nonroot, loop root
def row7 (n : Int) : Int := 6*n^3*(n - 2)*(n - 1) -- C: 2cycle nonroot, loop member
def row8 (n : Int) : Int := 3*n^3*(n - 3)*(n - 2)^2 -- C: 2cycle nonroot, loop outside
def row9 (n : Int) : Int := 6*(n - 2)*(n - 1)^2*(n^2 - 3*n + 3) -- C: 3cycle root
def row10 (n : Int) : Int := 2*n^2*(n - 3)*(n - 2)*(n^2 - 3*n + 3) -- C: 3cycle nonroot
def row11 (n : Int) : Int := 6*(n - 3)*(n - 2)*(n - 1)^4 -- O: 3path
def row12 (n : Int) : Int := 6*n*(n - 2)*(n - 1)^3 -- O: 2path, loop start
def row13 (n : Int) : Int := 6*n*(n - 1)^4 -- O: 2path, loop middle
def row14 (n : Int) : Int := 6*n*(n - 2)^2*(n - 1)^2 -- O: 2path, loop end
def row15 (n : Int) : Int := 6*n*(n - 3)*(n - 2)*(n - 1)^3 -- O: 2path, loop outside
def row16 (n : Int) : Int := 6*n^2*(n - 2)*(n - 1) -- O: 1path, both end loops
def row17 (n : Int) : Int := 6*n^2*(n - 2)*(n - 1)^2 -- O: 1path, start loop and outside
def row18 (n : Int) : Int := 6*n^2*(n - 2)^2*(n - 1) -- O: 1path, end loop and outside
def row19 (n : Int) : Int := 3*n^2*(n - 3)*(n - 2)*(n - 1)^2 -- O: 1path, both outside loops
def row20 (n : Int) : Int := 6*n*(n - 2)^2*(n - 1)^2 -- O: 1path, 2cycle start
def row21 (n : Int) : Int := 6*n*(n - 2)^3*(n - 1) -- O: 1path, 2cycle end
def row22 (n : Int) : Int := 3*n*(n - 3)*(n - 2)^2*(n - 1)^2 -- O: 1path, 2cycle disjoint
theorem closed_rows (n : Int) : row1 n + row2 n + row3 n + row4 n + row5 n + row6 n + row7 n + row8 n + row9 n + row10 n = 6*(n-1)^2*(n^4-n^3-5*n^2+10*n-6) := by
  simp only [row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one, Int.mul_assoc]
  simp only [Int.mul_comm n 2, Int.mul_comm n 3, Int.mul_comm n 4, Int.mul_comm n 5, Int.mul_comm n 6, Int.mul_comm n 7, Int.mul_comm n 8, Int.mul_comm n 9, Int.mul_comm n 10, Int.mul_comm n 12, Int.mul_comm n 15, Int.mul_comm n 16, Int.mul_comm n 17, Int.mul_comm n 19, Int.mul_comm n 25, Int.mul_comm n 28, Int.mul_comm n 29, Int.mul_left_comm n 2, Int.mul_left_comm n 3, Int.mul_left_comm n 4, Int.mul_left_comm n 5, Int.mul_left_comm n 6, Int.mul_left_comm n 7, Int.mul_left_comm n 8, Int.mul_left_comm n 9, Int.mul_left_comm n 10, Int.mul_left_comm n 12, Int.mul_left_comm n 15, Int.mul_left_comm n 16, Int.mul_left_comm n 17, Int.mul_left_comm n 19, Int.mul_left_comm n 25, Int.mul_left_comm n 28, Int.mul_left_comm n 29]
  omega
theorem open_rows (n : Int) : row11 n + row12 n + row13 n + row14 n + row15 n + row16 n + row17 n + row18 n + row19 n + row20 n + row21 n + row22 n = 6*(n-1)*(3*n^5-15*n^4+29*n^3-28*n^2+16*n-6) := by
  simp only [row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one, Int.mul_assoc]
  simp only [Int.mul_comm n 2, Int.mul_comm n 3, Int.mul_comm n 4, Int.mul_comm n 5, Int.mul_comm n 6, Int.mul_comm n 7, Int.mul_comm n 8, Int.mul_comm n 9, Int.mul_comm n 10, Int.mul_comm n 12, Int.mul_comm n 15, Int.mul_comm n 16, Int.mul_comm n 17, Int.mul_comm n 19, Int.mul_comm n 25, Int.mul_comm n 28, Int.mul_comm n 29, Int.mul_left_comm n 2, Int.mul_left_comm n 3, Int.mul_left_comm n 4, Int.mul_left_comm n 5, Int.mul_left_comm n 6, Int.mul_left_comm n 7, Int.mul_left_comm n 8, Int.mul_left_comm n 9, Int.mul_left_comm n 10, Int.mul_left_comm n 12, Int.mul_left_comm n 15, Int.mul_left_comm n 16, Int.mul_left_comm n 17, Int.mul_left_comm n 19, Int.mul_left_comm n 25, Int.mul_left_comm n 28, Int.mul_left_comm n 29]
  omega
#print axioms closed_rows
#print axioms open_rows
end A396659
