import KernelSymmetry
import OrbitData
set_option warningAsError true
namespace A396659Counting
open A396659Trail Matrix
open scoped BigOperators
open A396659General in
theorem kernel_local_relabel {V W : Type} [DecidableEq V] [DecidableEq W]
    (f : V → W) (P : V → Prop)
    (hinj : ∀ a b, P a → P b → f a = f b → a=b)
    (t : V) (ht : P t) (E : Fin 3 → V×V)
    (he : ∀ i, P (E i).1 ∧ P (E i).2) :
    kernel3 (f t) (fun i => (f (E i).1,f (E i).2)) = kernel3 t E := by
  have hEq (a b : V) (ha : P a) (hb : P b) : f a=f b ↔ a=b :=
    ⟨hinj a b ha hb, congrArg f⟩
  ext h k
  simp only [kernel3, Matrix.of_apply,hEq _ _ (he k).1 ht,hEq _ _ (he h).1 ht,
    hEq _ _ (he h).2 ht,hEq _ _ (he h).1 (he k).1,hEq _ _ (he h).2 (he k).1]

noncomputable def natMissingArc {n : Nat} (M : MissingState n) (i : Fin 3) : Arc :=
  ((missingArc M i).1.val,(missingArc M i).2.val)

theorem natMissingArc_mem {n : Nat} (M : MissingState n) (i : Fin 3) :
    natMissingArc M i ∈ absent n M.val.1 := by
  apply (mem_absent _ _ _).mpr
  exact ⟨(mem_complete n _).mpr ⟨(missingArc M i).1.isLt,(missingArc M i).2.isLt⟩,
    by rw [natMissingArc,missingArc_val]; exact ((Finset.equivFinOfCardEq M.property.2.1).symm i).property⟩

theorem kernel_nat {n : Nat} (M : MissingState n) :
    kernel3 M.val.2 (missingArc M) = kernel3 M.val.2.val (natMissingArc M) := by
  exact (kernel_relabel Fin.val (fun _ _ h => Fin.ext h) M.val.2 (missingArc M)).symm

noncomputable def normalizedTuple {n : Nat} (M : MissingState n) (i : Fin 3) : Arc :=
  let R := absent n M.val.1
  (A396659General.relabel R (natMissingArc M i).1,A396659General.relabel R (natMissingArc M i).2)

theorem normalized_kernel {n : Nat} (M : MissingState n) :
    kernel3 M.val.2 (missingArc M) =
      kernel3 (A396659General.relabel (absent n M.val.1) M.val.2.val) (normalizedTuple M) := by
  rw [kernel_nat]
  let R := absent n M.val.1
  let P := fun v => A396659General.appears R v ∨ v=0
  symm
  apply kernel_local_relabel (A396659General.relabel R) P
  · exact A396659General.relabel_injective R
  · exact A396659General.endpoint_appears R _ (state_missing_bal n M)
  · intro i
    have h := A396659General.arc_appears R _ (natMissingArc_mem M i)
    exact ⟨Or.inl h.1,Or.inl h.2⟩

theorem normalized_tuple_bounds {n : Nat} (M : MissingState n) :
    (∀ i, (normalizedTuple M i).1≤3 ∧ (normalizedTuple M i).2≤3) ∧
    A396659General.relabel (absent n M.val.1) M.val.2.val≤3 := by
  let R := absent n M.val.1
  have hlen : R.length=3 := (absent_card n M.val.1 M.property.1).trans M.property.2.1
  have hb := state_missing_bal n M
  refine ⟨?_,A396659General.relabel_bound R _ _ hlen hb (A396659General.endpoint_appears R _ hb)⟩
  intro i
  have h := A396659General.arc_appears R _ (natMissingArc_mem M i)
  exact ⟨A396659General.relabel_bound R _ _ hlen hb (Or.inl h.1),
    A396659General.relabel_bound R _ _ hlen hb (Or.inl h.2)⟩
#print axioms normalized_kernel
#print axioms normalized_tuple_bounds
end A396659Counting
