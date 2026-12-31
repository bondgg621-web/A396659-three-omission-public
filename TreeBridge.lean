import AllTreesCounting
import DirectedTreePort
set_option warningAsError true
namespace A396659Counting
open A396659Trail MatrixTreePort
open scoped BigOperators

theorem path_iterate_forward {n : Nat} (t : Fin n) (P : Fin n → Fin n) {x : Nat}
    (h : ParentPath (pNat t (fun v => (P v).val)) t.val x) :
    ∀ v : Fin n, v.val=x → ∃ k, (P^[k]) v=t := by
  induction h with
  | done => intro v hv; exact ⟨0,Fin.ext hv⟩
  | @step x y he hpath ih =>
    intro v hv
    have hxn : x<n := hv ▸ v.isLt
    unfold pNat at he
    rw [dif_pos hxn] at he
    by_cases ht : x=t.val
    · exact ⟨0,Fin.ext (hv.trans ht)⟩
    · simp only [if_neg ht,Option.some.injEq] at he
      have hx : (⟨x,hxn⟩ : Fin n)=v := Fin.ext hv.symm
      rw [hx] at he
      obtain ⟨k,hk⟩ := ih (P v) he
      exact ⟨k+1,by simpa [Function.iterate_succ_apply] using hk⟩

theorem path_iterate_backward {n : Nat} (t : Fin n) (P : Fin n → Fin n) (v : Fin n) (k : Nat)
    (h : (P^[k]) v=t) : ParentPath (pNat t (fun v => (P v).val)) t.val v.val := by
  induction k generalizing v with
  | zero =>
    have hv : v=t := h
    subst v; exact ParentPath.done
  | succ k ih =>
    by_cases hv : v=t
    · subst v; exact ParentPath.done
    · have hp : (P^[k]) (P v)=t := by simpa [Function.iterate_succ_apply] using h
      apply ParentPath.step _ (ih (P v) hp)
      unfold pNat
      rw [dif_pos v.isLt,if_neg (fun h => hv (Fin.ext h))]

abbrev Allowed {n : Nat} (F : List Arc) (t : Fin n) :=
  {f : {v : Fin n // v≠t} → Fin n // Acyclic f ∧ ∀ v, (f v).val∈outgoing F v.val.val}
noncomputable instance allowedFintype {n : Nat} (F : List Arc) (t : Fin n) : Fintype (Allowed F t) := Fintype.ofFinite _

theorem withRoot_restrict {n : Nat} (t : Fin n) (P : Fin n → Fin n) (h : P t=t) :
    withRoot (fun v : {v : Fin n // v≠t} => P v.val)=P := by
  funext v
  by_cases hv : v=t <;> simp [withRoot,hv,h]

def toAllowed {n : Nat} (F : List Arc) (t : Fin n) (P : TreeFor F t) : Allowed F t := by
  refine ⟨fun v => P.val v.val,?_,fun v => P.property.2.1 v.val v.property⟩
  unfold Acyclic
  rw [withRoot_restrict t P.val P.property.1]
  exact fun v => path_iterate_forward t P.val (P.property.2.2 v) v rfl

def fromAllowed {n : Nat} (F : List Arc) (t : Fin n) (f : Allowed F t) : TreeFor F t := by
  refine ⟨withRoot f.val,by simp [withRoot],?_,?_⟩
  · intro v hv
    rw [withRoot_of_ne f.val hv]
    exact f.property.2 ⟨v,hv⟩
  · intro v
    obtain ⟨k,hk⟩ := f.property.1 v
    exact path_iterate_backward t (withRoot f.val) v k hk

def treeAllowedEquiv {n : Nat} (F : List Arc) (t : Fin n) : TreeFor F t ≃ Allowed F t where
  toFun := toAllowed F t
  invFun := fromAllowed F t
  left_inv P := Subtype.ext (withRoot_restrict t P.val P.property.1)
  right_inv f := by
    apply Subtype.ext
    funext v
    exact withRoot_of_ne f.val v.property

def weights {n : Nat} (F : List Arc) : Matrix (Fin n) (Fin n) Int := Matrix.of fun v w => if (v.val,w.val)∈F then 1 else 0

open Classical in
theorem weights_product {n : Nat} (F : List Arc) (t : Fin n) (f : {v : Fin n // v≠t} → Fin n) :
    (∏ i : {v : Fin n // v≠t}, weights F i.val (f i)) = if ∀ i, (f i).val∈outgoing F i.val.val then 1 else 0 := by
  by_cases h : ∀ i, (f i).val∈outgoing F i.val.val
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i hi
    simp [weights,(repeat_choices F i.val.val (f i).val).mp (h i)]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hnot : (i.val.val,(f i).val)∉F := fun he => hi ((repeat_choices F i.val.val (f i).val).mpr he)
    simp [weights,hnot]

open Classical in
theorem allowed_card_det {n : Nat} (F : List Arc) (t : Fin n) :
    ((laplacian (weights F)).submatrix (Subtype.val : {v : Fin n // v≠t} → Fin n) Subtype.val).det = (Fintype.card (Allowed F t) : Int) := by
  rw [matrix_tree_parent_sum]
  simp only [weights_product]
  let S : Finset ({v : Fin n // v≠t} → Fin n) := Finset.univ.filter (fun f => Acyclic f ∧ ∀ i, (f i).val∈outgoing F i.val.val)
  have hsum : (∑ f : {v : Fin n // v≠t} → Fin n, if Acyclic f then if ∀ i, (f i).val∈outgoing F i.val.val then (1:Int) else 0 else 0) = (S.card : Int) := by
    have h := Finset.card_filter (fun f : {v : Fin n // v≠t} → Fin n => Acyclic f ∧ ∀ i, (f i).val∈outgoing F i.val.val) Finset.univ
    have H := congrArg (fun x : Nat => (x : Int)) h
    push_cast at H
    simpa only [ite_and,S] using H.symm
  rw [hsum]
  have he : S.card = Fintype.card (Allowed F t) := by
    rw [← Fintype.card_coe S]
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl _) (fun f => by simp [S])
  exact_mod_cast he

theorem tree_card_det {n : Nat} (F : List Arc) (t : Fin n) :
    ((laplacian (weights F)).submatrix (Subtype.val : {v : Fin n // v≠t} → Fin n) Subtype.val).det = (Fintype.card (TreeFor F t) : Int) := by
  rw [allowed_card_det,Fintype.card_congr (treeAllowedEquiv F t)]

#print axioms tree_card_det
end A396659Counting
