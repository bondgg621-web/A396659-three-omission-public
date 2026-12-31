import LowRank
import TreeBridge
set_option warningAsError true
namespace A396659Counting
open Matrix MatrixTreePort
open scoped BigOperators

variable {n : Nat}
abbrev Nonroot (t : Fin n) := {v : Fin n // v≠t}

def arcWeight (E : Fin 3 → Fin n × Fin n) (i j : Fin n) : ℚ := if ∃ h, E h=(i,j) then 0 else 1

def colUpdate (t : Fin n) (E : Fin 3 → Fin n × Fin n) : Matrix (Nonroot t) (Fin 3) ℚ :=
  Matrix.of fun i h => if (E h).1=i.val then 1 else 0

def rowUpdate (t : Fin n) (E : Fin 3 → Fin n × Fin n) : Matrix (Fin 3) (Nonroot t) ℚ :=
  Matrix.of fun h j => (if (E h).1=j.val then 1 else 0) - (if (E h).2=j.val then 1 else 0)

theorem arcWeight_sum (E : Fin 3 → Fin n × Fin n) (hE : Function.Injective E) (i j : Fin n) :
    arcWeight E i j = 1 - ∑ h : Fin 3, if E h=(i,j) then (1:ℚ) else 0 := by
  classical
  by_cases H : ∃ h, E h=(i,j)
  · obtain ⟨h,he⟩ := H
    rw [arcWeight,if_pos ⟨h,he⟩,Finset.sum_eq_single h]
    · simp [he]
    · intro a ha hne
      exact if_neg (fun H : E a=(i,j) => hne (hE (H.trans he.symm)))
    · simp
  · rw [arcWeight,if_neg H]
    have hz : (∑ h : Fin 3, if E h=(i,j) then (1:ℚ) else 0)=0 := Finset.sum_eq_zero (fun h _ => if_neg (fun he => H ⟨h,he⟩))
    rw [hz,sub_zero]

theorem row_sum_missing (E : Fin 3 → Fin n × Fin n) (hE : Function.Injective E) (i : Fin n) :
    (∑ j : Fin n, arcWeight E i j) = n - ∑ h : Fin 3, if (E h).1=i then (1:ℚ) else 0 := by
  simp only [arcWeight_sum E hE,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat, mul_one]
  rw [Finset.sum_comm]
  apply congrArg (fun x : ℚ => n-x)
  apply Finset.sum_congr rfl
  intro h _
  by_cases he : (E h).1=i
  · have H : ∀ j : Fin n, E h=(i,j) ↔ (E h).2=j := fun j => ⟨fun e => congrArg Prod.snd e,fun e => Prod.ext he e⟩
    simp [H,he]
  · have H : ∀ j : Fin n, E h≠(i,j) := fun j e => he (congrArg Prod.fst e)
    simp [H,he]

theorem reduced_missing_matrix (t : Fin n) (E : Fin 3 → Fin n × Fin n) (hE : Function.Injective E) :
    (laplacian (Matrix.of (arcWeight E))).submatrix (Subtype.val : Nonroot t → Fin n) Subtype.val =
      base (n:ℚ) - colUpdate t E*rowUpdate t E := by
  classical
  ext i j
  rw [Matrix.submatrix_apply,laplacian_apply]
  simp only [Matrix.of_apply]
  rw [row_sum_missing E hE,arcWeight_sum E hE]
  simp only [base,J,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,Matrix.mul_apply,colUpdate,rowUpdate]
  by_cases he : i=j
  · subst j
    simp only [Matrix.one_apply_eq, mul_one, if_pos]
    have H : ∀ h : Fin 3,
        (if (E h).1=i.val then (1:ℚ) else 0)*((if (E h).1=i.val then (1:ℚ) else 0) - (if (E h).2=i.val then (1:ℚ) else 0)) =
        (if (E h).1=i.val then (1:ℚ) else 0) - (if E h=(i.val,i.val) then (1:ℚ) else 0) := by
      intro h
      by_cases ha : (E h).1=i.val <;> by_cases hb : (E h).2=i.val <;> simp [Prod.ext_iff,ha,hb]
    rw [Finset.sum_congr rfl (fun h _ => H h),Finset.sum_sub_distrib]
    ring
  · have hev : i.val≠j.val := fun H => he (Subtype.ext H)
    simp only [Matrix.one_apply_ne he,if_neg hev,mul_zero,zero_sub]
    have H : ∀ h : Fin 3,
        (if (E h).1=i.val then (1:ℚ) else 0)*((if (E h).1=j.val then (1:ℚ) else 0) - (if (E h).2=j.val then (1:ℚ) else 0)) =
        -(if E h=(i.val,j.val) then (1:ℚ) else 0) := by
      intro h
      by_cases ha : (E h).1=i.val
      · have hb : (E h).1≠j.val := fun hh => hev (ha.symm.trans hh)
        by_cases hc : (E h).2=j.val <;> simp [Prod.ext_iff,ha,hb,hc,hev]
      · simp [Prod.ext_iff,ha]
    rw [Finset.sum_congr rfl (fun h _ => H h),Finset.sum_neg_distrib]
    ring

theorem sum_subtype_indicator (t v : Fin n) (f : Nonroot t → ℚ) :
    (∑ i : Nonroot t, if v=i.val then f i else 0) = if h : v=t then 0 else f ⟨v,h⟩ := by
  classical
  by_cases hv : v=t
  · rw [dif_pos hv]
    exact Finset.sum_eq_zero (fun i _ => if_neg (fun he => i.property (he.symm.trans hv)))
  · rw [dif_neg hv,Finset.sum_eq_single ⟨v,hv⟩]
    · simp
    · intro i hi hne
      exact if_neg (fun he => hne (Subtype.ext he.symm))
    · simp

def kernel3 {V : Type} [DecidableEq V] (t : V) (E : Fin 3 → V×V) : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun h k =>
    if (E k).1=t then 0 else
      (if (E h).1=t then 0 else (if (E h).1=(E k).1 then 1 else 0)+1) -
      (if (E h).2=t then 0 else (if (E h).2=(E k).1 then 1 else 0)+1)

theorem inverse_col (t : Fin n) (E : Fin 3 → Fin n × Fin n) (i : Nonroot t) (k : Fin 3) :
    ((baseInverse (n:ℚ) : Matrix (Nonroot t) (Nonroot t) ℚ) * colUpdate t E) i k = if (E k).1=t then 0 else
      (n:ℚ)⁻¹*((if i.val=(E k).1 then 1 else 0)+1) := by
  classical
  simp only [Matrix.mul_apply,baseInverse,colUpdate,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,J,Matrix.of_apply, mul_ite,mul_one,mul_zero]
  rw [sum_subtype_indicator t (E k).1]
  split <;> simp_all [Matrix.one_apply,Subtype.ext_iff]

theorem small_kernel (t : Fin n) (E : Fin 3 → Fin n × Fin n) :
    rowUpdate t E*(baseInverse (n:ℚ)*colUpdate t E)=(n:ℚ)⁻¹ • kernel3 t E := by
  classical
  ext h k
  simp only [Matrix.mul_apply,rowUpdate,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,kernel3]
  simp only [← Matrix.mul_apply]
  simp only [inverse_col]
  by_cases hk : (E k).1=t
  · simp [hk]
  · simp only [if_neg hk,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul]
    rw [sum_subtype_indicator t (E h).1,sum_subtype_indicator t (E h).2]
    by_cases ha : (E h).1=t <;> by_cases hb : (E h).2=t <;> simp [ha,hb] <;> ring

theorem nonroot_card (t : Fin n) : Fintype.card (Nonroot t)=n-1 := by
  rw [Fintype.card_subtype_compl (fun v : Fin n => v=t),Fintype.card_fin,Fintype.card_subtype_eq]

theorem base_det_nonroot (t : Fin n) (hn : 2≤n) : (base (n:ℚ) : Matrix (Nonroot t) (Nonroot t) ℚ).det = (n:ℚ)^(n-2) := by
  have hn0 : (n:ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  rw [base_det _ hn0,nonroot_card]
  have hexp : n-1=n-2+1 := by omega
  rw [Nat.cast_sub (by omega : 1≤n),hexp,pow_succ]
  field_simp

theorem small_det (t : Fin n) (E : Fin 3 → Fin n × Fin n) (hE : Function.Injective E) (hn : 2≤n) :
    ((laplacian (Matrix.of (arcWeight E))).submatrix (Subtype.val : Nonroot t → Fin n) Subtype.val).det =
      (n:ℚ)^(n-2)*((1 : Matrix (Fin 3) (Fin 3) ℚ) - (n:ℚ)⁻¹ • kernel3 t E).det := by
  have hn0 : (n:ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hc : (Fintype.card (Nonroot t):ℚ)=n-1 := by rw [nonroot_card,Nat.cast_sub (by omega : 1≤n)]; simp
  rw [reduced_missing_matrix t E hE,lowrank_det _ hn0 hc,base_det_nonroot t hn,small_kernel]

#print axioms small_det
#print axioms small_kernel
#print axioms reduced_missing_matrix
end A396659Counting
