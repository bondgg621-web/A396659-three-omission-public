import RelabelPattern
set_option warningAsError true
namespace A396659Counting
open A396659Trail Matrix
open scoped BigOperators

def dropFactor (n a : Nat) : ℚ := if a=0 then 1 else if a=1 then (n:ℚ)-1 else ((n:ℚ)-1)*((n:ℚ)-2)

theorem dropFactor_ne_zero (n a : Nat) (hn : 3≤n) : dropFactor n a≠0 := by
  unfold dropFactor
  split
  · norm_num
  · have h1 : (1:ℚ)<n := by exact_mod_cast (by omega : 1<n)
    have h2 : (2:ℚ)<n := by exact_mod_cast (by omega : 2<n)
    split
    · exact sub_ne_zero.mpr (ne_of_gt h1)
    · exact mul_ne_zero (sub_ne_zero.mpr (ne_of_gt h1)) (sub_ne_zero.mpr (ne_of_gt h2))

theorem factorial_drop (n a : Nat) (hn : 3≤n) (ha : a≤2) :
    ((n-a-1).factorial : ℚ) = ((n-1).factorial : ℚ) / dropFactor n a := by
  have hc : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases hc with rfl|rfl|rfl
  · simp [dropFactor]
  · have he : n-1=(n-1-1)+1 := by omega
    rw [dropFactor,if_neg (by decide : (1:Nat)≠0),if_pos rfl]
    nth_rw 2 [he]
    rw [Nat.factorial_succ,Nat.cast_mul]
    have hcast : ((n-1-1+1:Nat):ℚ)=(n:ℚ)-1 := by rw [←he,Nat.cast_sub (by omega : 1≤n)]; norm_num
    rw [hcast]
    have hne : (n:ℚ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n≠1))
    apply (eq_div_iff hne).mpr
    ring
  · have he1 : n-1=(n-2-1)+2 := by omega
    rw [dropFactor,if_neg (by decide : (2:Nat)≠0),if_neg (by decide : (2:Nat)≠1)]
    have hf : (n-1).factorial=(n-1)*(n-2)*(n-2-1).factorial := by
      have h1 : n-1=(n-2-1)+1+1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ,Nat.factorial_succ]
      have h2 : n-2-1+1=n-2 := by omega
      rw [h2]
      have h3 : n-2+1=n-1 := by omega
      rw [h3]
      ring
    rw [hf]
    push_cast [Nat.cast_sub (by omega : 1≤n),Nat.cast_sub (by omega : 2≤n)]
    have hn1 : (n:ℚ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n≠1))
    have hn2 : (n:ℚ)-2≠0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n≠2))
    apply (eq_div_iff (mul_ne_zero hn1 hn2)).mpr
    ring

def missingTail {n : Nat} (M : MissingState n) (v : Fin n) : Nat := outD (absent n M.val.1) v.val
def retainedDegree {n : Nat} (M : MissingState n) (v : Fin n) : Nat := outD (retained n M.val.1) v.val

theorem tail_le_two {n : Nat} (M : MissingState n) (v : Fin n) : missingTail M v≤2 := by
  unfold missingTail
  apply three_missing_tail_le_two _ M.val.2.val
  · rw [absent_card _ _ M.property.1,M.property.2.1]
  · exact List.filter_sublist.nodup (complete_nodup n)
  · exact state_missing_bal n M

theorem degree_eq {n : Nat} (M : MissingState n) (v : Fin n) :
    retainedDegree M v=n-missingTail M v := by
  exact retained_outdegree n _ _ v.val v.isLt (complement_perm _ _)

theorem factorial_weight {n : Nat} (hn : 3≤n) (M : MissingState n) :
    ((∏ v : Fin n, if v=M.val.2 then (retainedDegree M v).factorial else
      (retainedDegree M v-1).factorial):ℕ) * retainedDegree M M.val.2 =
      (retainedDegree M M.val.2)^2 * ∏ v : Fin n, (retainedDegree M v-1).factorial := by
  classical
  let t := M.val.2
  have hd : ∀ v : Fin n, 0<retainedDegree M v := state_positive n hn M
  have hr : (retainedDegree M t).factorial=retainedDegree M t*(retainedDegree M t-1).factorial := by
    have h : retainedDegree M t=(retainedDegree M t-1)+1 := by have := hd t; omega
    conv_lhs => rw [h,Nat.factorial_succ]
    rw [←h]
  have H (v : Fin n) : (if v=t then (retainedDegree M v).factorial else (retainedDegree M v-1).factorial) =
      (if v=t then retainedDegree M t else 1)*(retainedDegree M v-1).factorial := by
    by_cases h : v=t
    · subst v; simp [hr]
    · simp [h]
  change (∏ v : Fin n, if v=t then (retainedDegree M v).factorial else (retainedDegree M v-1).factorial)*retainedDegree M t = _
  simp_rw [H]
  rw [Finset.prod_mul_distrib]
  have hp : (∏ v : Fin n, if v=t then retainedDegree M t else 1)=retainedDegree M t := by
    simp
  rw [hp]
  ring

theorem fact_prod_ratio {n : Nat} (hn : 3≤n) (M : MissingState n) :
    (∏ v : Fin n, ((retainedDegree M v-1).factorial:ℚ)) =
      ((n-1).factorial:ℚ)^n / ∏ v : Fin n, dropFactor n (missingTail M v) := by
  simp_rw [degree_eq M,fun v : Fin n => factorial_drop n (missingTail M v) hn (tail_le_two M v)]
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
noncomputable def normalizedSummand {n : Nat} (M : MissingState n) : ℚ :=
    ((1 : Matrix (Fin 3) (Fin 3) ℚ) - (n:ℚ)⁻¹ • kernel3 M.val.2 (missingArc M)).det *
      ((n:ℚ)-(missingTail M M.val.2 : ℚ))^2 /
      ((n:ℚ)^2 * ∏ v : Fin n, dropFactor n (missingTail M v))

theorem normalized_count (n : Nat) (hn : 3≤n) :
    (T n (n*n-2):ℚ) / ((n.factorial:ℚ)^n) =
      ∑ M : MissingState n, normalizedSummand M := by
  rw [collision_count_by_missing_trees n hn]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro M _
  have h := congrArg (fun x : Nat => (x:ℚ)) (factorial_weight hn M)
  push_cast at h
  change (Fintype.card (TreeFor (retained n M.val.1) M.val.2):ℚ) *
    (∏ v : Fin n, (if v=M.val.2 then ((retainedDegree M v).factorial : ℚ) else ((retainedDegree M v-1).factorial : ℚ))) *
    (retainedDegree M M.val.2 : ℚ) / ((n.factorial:ℚ)^n) = normalizedSummand M
  rw [mul_assoc, h, fact_prod_ratio hn M, tree_card_small_det M hn,normalizedSummand,degree_eq M]
  have hle : missingTail M M.val.2 ≤ n := by have := tail_le_two M M.val.2; omega
  rw [Nat.cast_sub hle]
  have hn0 : (n:ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hf0 : ((n-1).factorial:ℚ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero (n-1))
  have hp0 : (∏ v : Fin n, dropFactor n (missingTail M v))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun v _ => dropFactor_ne_zero n _ hn)
  have hfac : n.factorial=n*(n-1).factorial := by
    have he : n=(n-1)+1 := by omega
    conv_lhs => rw [he,Nat.factorial_succ]
    rw [←he]
  rw [hfac,Nat.cast_mul,mul_pow]
  have hexp : n=n-2+2 := by omega
  have hpow : (n:ℚ)^n=(n:ℚ)^(n-2)*(n:ℚ)^2 := by
    calc
      _ = (n:ℚ)^(n-2+2) := congrArg (fun k : Nat => (n:ℚ)^k) hexp
      _ = _ := pow_add _ _ _
  rw [hpow]
  field_simp
  ring
#print axioms normalized_count
#print axioms factorial_weight
#print axioms fact_prod_ratio
end A396659Counting
