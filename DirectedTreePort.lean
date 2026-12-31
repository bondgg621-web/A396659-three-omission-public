/-
Adapted from Samuel Schlesinger, CslibFrontier, commit 57deffba5aa1438aa6968467c097315681bf5033.
Original copyright (c) 2026 Samuel Schlesinger. Apache-2.0; see retained LICENSE.
Changes: extracted the parent-function determinant proof independent of Digraph infrastructure; ported to Mathlib v4.19.0; exposed withRoot and Acyclic for our bridge.
Source: https://github.com/cslib-community/cslib-frontier/blob/57deffba5aa1438aa6968467c097315681bf5033/CslibFrontier/Foundations/Combinatorics/Digraph/MatrixTree.lean
Source of laplacian/determinant rank lemma: same revision, Foundations/LinearAlgebra/Matrix/Laplacian.lean
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Find
set_option warningAsError true
namespace A396659Counting.MatrixTreePort
open Matrix
section Lap
variable {κ R : Type*} [Fintype κ] [DecidableEq κ]
def laplacian [AddCommGroup R] (A : Matrix κ κ R) : Matrix κ κ R :=
  diagonal (fun u => ∑ v, A u v) - A

/-- The entries of the Laplacian. -/
theorem laplacian_apply [AddCommGroup R] (A : Matrix κ κ R) (u v : κ) :
    laplacian A u v = (if u = v then ∑ w, A u w else 0) - A u v := by
  rw [laplacian, Matrix.sub_apply, diagonal_apply]

/-- A square matrix whose off-diagonal nonzero entries `M i j` all satisfy `d i < d j` for a
weight `d` has determinant the product of its diagonal entries. -/
theorem det_eq_prod_diag_of_weight [CommRing R] (M : Matrix κ κ R) (d : κ → ℕ)
    (hM : ∀ i j, i ≠ j → M i j ≠ 0 → d i < d j) :
    M.det = ∏ i, M i i := by
  rw [det_apply, Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    obtain ⟨i, hi⟩ := not_forall.1 (mt Equiv.ext hσ)
    suffices ∃ j, M (σ j) j = 0 by
      obtain ⟨j, hj⟩ := this
      rw [Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ j) hj, smul_zero]
    by_contra! h
    have hle : ∀ j, d (σ j) ≤ d j := fun j => by
      by_cases hj : σ j = j
      · rw [hj]
      · exact (hM _ _ hj (h j)).le
    have hsum : ∑ j, d (σ j) = ∑ j, d j := Equiv.sum_comp σ d
    have := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hM _ _ hi (h i)⟩
    omega
  · simp


end Lap

section Parent
variable {V : Type*} {r : V}
def withRoot [DecidableEq V] (f : {v // v ≠ r} → V) (v : V) : V :=
  if h : v = r then r else f ⟨v, h⟩

theorem withRoot_of_ne [DecidableEq V] (f : {v // v ≠ r} → V) {v : V} (h : v ≠ r) :
    withRoot f v = f ⟨v, h⟩ := by
  simp [withRoot, h]

/-- Iterating the parent function reaches `r` from every vertex. -/
def Acyclic [DecidableEq V] (f : {v // v ≠ r} → V) : Prop :=
  ∀ v, ∃ n, (withRoot f)^[n] v = r


end Parent

section Det
variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R] {r : V}
private def parentMatrix (f : {v // v ≠ r} → V) : Matrix {v // v ≠ r} {v // v ≠ r} R :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if f i = (j : V) then 1 else 0)

private theorem det_parentMatrix_of_not_acyclic {f : {v // v ≠ r} → V} (hf : ¬ Acyclic f) :
    (parentMatrix f : Matrix _ _ R).det = 0 := by
  classical
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, ∀ n, (withRoot f)^[n] v₀ ≠ r := by
    by_contra! h
    exact hf h
  let C (v : V) : Prop := ∀ n, (withRoot f)^[n] v ≠ r
  have hC (i : {v // v ≠ r}) : C i ↔ C (f i) :=
    ⟨fun h n => by simpa [Function.iterate_succ_apply, withRoot_of_ne f i.property] using h (n + 1),
      fun h n => Nat.casesOn n i.property fun n => by
        simpa [Function.iterate_succ_apply, withRoot_of_ne f i.property] using h n⟩
  let c (j : {v // v ≠ r}) : R := if C j then 1 else 0
  have hker (i : {v // v ≠ r}) : ∑ j, c j • (parentMatrix f : Matrix _ _ R) i j = 0 := by
    simp only [smul_eq_mul, mul_comm (c _), parentMatrix, Matrix.of_apply, sub_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hfi : f i = r
    · rw [Finset.sum_eq_zero fun j _ =>
          ite_eq_right_iff.mpr fun h => absurd (h.symm.trans hfi) j.property, sub_zero]
      exact if_neg (fun h => (hC i).1 h 0 hfi)
    · rw [Finset.sum_eq_single ⟨f i, hfi⟩
        (fun j _ hj => ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h.symm) hj) (by simp)]
      simp [c, hC i]
  have hcol := det_updateCol_sum (parentMatrix f : Matrix _ _ R) ⟨v₀, hv₀ 0⟩ c
  rw [show (fun k => ∑ i, c i • (parentMatrix f : Matrix _ _ R) k i) = 0 from funext hker,
    show c ⟨v₀, hv₀ 0⟩ = 1 from if_pos hv₀, one_smul] at hcol
  exact hcol.symm.trans (det_eq_zero_of_column_eq_zero ⟨v₀, hv₀ 0⟩ fun _ => by simp)

private theorem det_parentMatrix_of_acyclic {f : {v // v ≠ r} → V} (hf : Acyclic f) :
    (parentMatrix f : Matrix _ _ R).det = 1 := by
  classical
  let d (v : V) : ℕ := Nat.find (hf v)
  have hd (i : {v // v ≠ r}) : d (f i) < d i := by
    have h1 : (withRoot f)^[d i] i = r := Nat.find_spec (hf i)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero fun h0 : d i = 0 =>
      i.property (by rwa [h0, Function.iterate_zero_apply] at h1)
    rw [hm, Function.iterate_succ_apply, withRoot_of_ne f i.property] at h1
    exact hm ▸ Nat.lt_succ_of_le (Nat.find_min' (hf (f i)) h1)
  rw [← det_transpose]
  refine (det_eq_prod_diag_of_weight (parentMatrix f : Matrix _ _ R)ᵀ (fun i => d i)
    fun i j hij h => ?_).trans (Finset.prod_eq_one fun i _ => ?_)
  · simp only [transpose_apply, parentMatrix, Matrix.of_apply, Ne.symm hij, ↓reduceIte,
      zero_sub, ne_eq, neg_eq_zero, ite_eq_right_iff, Classical.not_imp] at h
    change d (i : V) < d (j : V)
    rw [← h.1]; exact hd j
  · have hne : f i ≠ i := fun h => (hd i).ne (congrArg d h)
    simp [parentMatrix, hne]

open Classical in
/-- The determinant of the parent matrix is `1` for an acyclic parent function and `0`
otherwise. -/
private theorem det_parentMatrix (f : {v // v ≠ r} → V) :
    (parentMatrix f : Matrix _ _ R).det = if Acyclic f then 1 else 0 := by
  split_ifs with hf
  · exact det_parentMatrix_of_acyclic hf
  · exact det_parentMatrix_of_not_acyclic hf

/-- The determinant of the reduced Laplacian expands over parent functions. -/
private theorem det_laplacian_submatrix_eq_sum (A : Matrix V V R) (r : V) :
    ((laplacian A).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val).det =
      ∑ f : {v // v ≠ r} → V, (∏ i : {v // v ≠ r}, A i (f i)) *
        (parentMatrix f : Matrix _ _ R).det := by
  classical
  have hrow : ((laplacian A).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val) =
      fun i : {v // v ≠ r} => ∑ u : V, A i u • fun j : {v // v ≠ r} =>
        (if i = j then (1 : R) else 0) - (if u = (j : V) then 1 else 0) := by
    funext i j
    rw [submatrix_apply, laplacian_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hij : i = j
    · subst hij
      simp
    · have : (i : V) ≠ j := fun h => hij (Subtype.ext h)
      simp [hij, this]
  rw [hrow]
  refine ((detRowAlternating : ({v // v ≠ r} → R) [⋀^{v // v ≠ r}]→ₗ[R] R).toMultilinearMap.map_sum
    (fun (i : {v // v ≠ r}) (u : V) => A i u • fun j : {v // v ≠ r} =>
      (if i = j then (1 : R) else 0) - (if u = (j : V) then 1 else 0))).trans
    (Finset.sum_congr rfl fun f _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl


open Classical in
/-- Parent-function weighted determinant expansion, using the same acyclicity criterion. -/
theorem matrix_tree_parent_sum (A : Matrix V V R) (r : V) :
    ((laplacian A).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val).det =
    ∑ f : {v // v ≠ r} → V, if Acyclic f then ∏ i : {v // v ≠ r}, A i (f i) else 0 := by
  classical
  rw [det_laplacian_submatrix_eq_sum]
  simp only [det_parentMatrix,mul_ite,mul_one,mul_zero]
#print axioms matrix_tree_parent_sum
end Det
end A396659Counting.MatrixTreePort
