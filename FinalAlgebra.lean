import PatternSum
set_option warningAsError true
namespace A396659Counting
open scoped BigOperators

theorem choose_rat2 (n : Nat) (hn : 3≤n) :
    ((n-1).choose 2:ℚ) = ((n:ℚ)-1)*((n:ℚ)-2)/2 := by
  have h := congrArg (fun x : Nat => (x:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose (n-1) 2)
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,Nat.sub_zero,mul_one, Nat.cast_mul, Nat.factorial_succ,Nat.factorial_zero] at h
  push_cast [Nat.cast_sub (by omega : 1≤n),Nat.cast_sub (by omega : 1≤n-1)] at h
  norm_num at h
  linarith

theorem choose_rat3 (n : Nat) (hn : 3≤n) :
    ((n-1).choose 3:ℚ) = ((n:ℚ)-1)*((n:ℚ)-2)*((n:ℚ)-3)/6 := by
  have h := congrArg (fun x : Nat => (x:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose (n-1) 3)
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,Nat.sub_zero,mul_one, Nat.cast_mul,Nat.factorial_succ,Nat.factorial_zero] at h
  push_cast [Nat.cast_sub (by omega : 1≤n),Nat.cast_sub (by omega : 1≤n-1),Nat.cast_sub (by omega : 2≤n-1)] at h
  norm_num at h
  linarith

theorem final_rank_combine (n : Nat) (hn : 3≤n) :
    ((n:ℚ)-1)*((3*(n:ℚ)-5)/((n:ℚ)^3*((n:ℚ)-1))) +
    (((n:ℚ)-1)*((n:ℚ)-2)/2)*(2*(11*(n:ℚ)^4-47*(n:ℚ)^3+69*(n:ℚ)^2-40*(n:ℚ)+6)/((n:ℚ)^4*((n:ℚ)-2)*((n:ℚ)-1)^2)) +
    (((n:ℚ)-1)*((n:ℚ)-2)*((n:ℚ)-3)/6)*(6*(2*(n:ℚ)-1)^2/((n:ℚ)^4*((n:ℚ)-1))) =
    (4*(n:ℚ)^3-17*(n:ℚ)^2+25*(n:ℚ)-13)/((n:ℚ)^2*((n:ℚ)-1)) := by
  have h0 : (n:ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  have h1 : (n:ℚ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n≠1))
  have h2 : (n:ℚ)-2≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n≠2))
  field_simp
  ring
#print axioms final_rank_combine
end A396659Counting
