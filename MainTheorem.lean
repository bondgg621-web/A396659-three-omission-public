import RankEvaluation
import FinalAlgebra
set_option warningAsError true
namespace A396659Counting
open A396659Trail Matrix
open scoped BigOperators

theorem A396659_closed_form (n : Nat) (hn : 3≤n) :
    (T n (n*n-2):ℚ)/((n.factorial:ℚ)^n) =
    (4*(n:ℚ)^3-17*(n:ℚ)^2+25*(n:ℚ)-13)/((n:ℚ)^2*((n:ℚ)-1)) := by
  rw [normalized_by_rank n hn,Fin.sum_univ_four]
  change ((n-1).choose 0:ℚ)*totalPattern n (standardSupport 0) +
    ((n-1).choose 1:ℚ)*totalPattern n (standardSupport 1) +
    ((n-1).choose 2:ℚ)*totalPattern n (standardSupport 2) +
    ((n-1).choose 3:ℚ)*totalPattern n (standardSupport 3) = _
  rw [rank_0 n hn,rank_1 n hn,rank_2 n hn,rank_3 n hn,Nat.choose_one_right,
    Nat.cast_sub (by omega : 1≤n),choose_rat2 n hn,choose_rat3 n hn]
  simp only [Nat.cast_one,mul_zero,zero_add]
  exact final_rank_combine n hn

theorem fact_eq_factorial (n : Nat) : fact n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact,Nat.factorial_succ,ih]

theorem A396659_target : targetStatement := by
  intro n hn
  have H := A396659_closed_form n hn
  have h0 : (n:ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  have h1 : (n:ℚ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n≠1))
  have hf : (n.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hh0 : (n:ℚ)^2*((n:ℚ)-1)≠0 := mul_ne_zero (pow_ne_zero _ h0) h1
  have hhf : (n.factorial:ℚ)^n≠0 := pow_ne_zero _ hf
  have HE := (div_eq_div_iff hhf hh0).mp H
  have H' : (T n (n*n-2):ℚ)*(n:ℚ)^2*((n:ℚ)-1) =
      (n.factorial:ℚ)^n*(4*(n:ℚ)^3-17*(n:ℚ)^2+25*(n:ℚ)-13) := by
    linear_combination HE
  rw [fact_eq_factorial]
  exact_mod_cast H'

#print axioms A396659_closed_form
#print axioms A396659_target
end A396659Counting
