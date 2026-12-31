import ActualWeight
set_option warningAsError true
namespace A396659Counting
open A396659General Matrix
open scoped BigOperators

noncomputable instance patternFintype (S : Finset Nat) : Fintype (Pattern S) := by
  classical
  let V := insert 0 S
  let B := (V ×ˢ V).powerset ×ˢ V
  let pred := fun p : Finset Arc × Nat => p.1.card=3 ∧
    (∀ e∈p.1, e.1∈V ∧ e.2∈V) ∧
    (∀ v∈S, ∃ e∈p.1, e.1=v ∨ e.2=v) ∧
    p.2∈V ∧ admissible p.1.toList p.2
  apply Fintype.ofFinset (B.filter pred)
  intro p
  change p∈B.filter pred ↔ pred p
  simp only [Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    simp only [B,Finset.mem_product,Finset.mem_powerset]
    exact ⟨fun e he => Finset.mem_product.mpr (h.2.1 e he),h.2.2.2.1⟩

noncomputable instance supportSetFintype (n : Nat) : Fintype (SupportSet n) := by
  classical
  apply Fintype.ofFinset (((Finset.range n).erase 0).powerset.filter (fun S => S.card≤3))
  intro S
  change _ ↔ S ⊆ (Finset.range n).erase 0 ∧ S.card≤3
  simp

noncomputable def totalPattern (n : Nat) (S : Finset Nat) : ℚ := ∑ P : Pattern S, patWeight n P

def standardSupport (r : Nat) : Finset Nat := (Finset.range (r+1)).erase 0

theorem standardSupport_card (r : Nat) : (standardSupport r).card=r := by
  rw [standardSupport,Finset.card_erase_of_mem (by simp),Finset.card_range]
  omega

theorem standardSupport_nozero (r : Nat) : 0∉standardSupport r := by simp [standardSupport]

theorem totalPattern_eq {S T : Finset Nat} (h : S.card=T.card) (h0 : 0∉S) (h0' : 0∉T) (n : Nat) :
    totalPattern n S=totalPattern n T := by
  unfold totalPattern
  apply Fintype.sum_equiv (sameCardPatternEquiv h h0 h0')
  intro P
  symm
  let e := (Finset.equivFinOfCardEq h).trans (Finset.equivFinOfCardEq (rfl : T.card=T.card)).symm
  exact patWeight_transport n P (extendByZero e) (extend_inj e h0 h0') (extend_zero e h0) (extend_map e) (extend_surj e)

theorem normalized_pattern_sum (n : Nat) (hn : 3≤n) :
    (A396659Trail.T n (n*n-2):ℚ)/((n.factorial:ℚ)^n) =
      ∑ S : SupportSet n, totalPattern n S.val := by
  rw [normalized_count n hn]
  have h := Fintype.sum_equiv (supportPatternEquiv n (by omega)) normalizedSummand
    (fun P : Σ S : SupportSet n, Pattern S.val => patWeight n P.2) (fun M => normalized_eq_pattern M)
  rw [h,Fintype.sum_sigma]
  rfl

def SizedSupport (n r : Nat) := {S : Finset Nat // S ∈ ((Finset.range n).erase 0).powersetCard r}
instance sizedSupportFintype (n r : Nat) : Fintype (SizedSupport n r) :=
  Fintype.ofFinset _ (fun _ => Iff.rfl)

def supportRankEquiv (n : Nat) : SupportSet n ≃ Σ r : Fin 4, SizedSupport n r.val where
  toFun S := ⟨⟨S.val.card,by have := S.property.2; omega⟩,
    ⟨S.val,Finset.mem_powersetCard.mpr ⟨S.property.1,rfl⟩⟩⟩
  invFun P := ⟨P.2.val,(Finset.mem_powersetCard.mp P.2.property).1,by
    have h := (Finset.mem_powersetCard.mp P.2.property).2
    have hl := P.1.isLt
    omega⟩
  left_inv S := Subtype.ext rfl
  right_inv P := by
    rcases P with ⟨r,S⟩
    have h : (⟨S.val.card,by have := (Finset.mem_powersetCard.mp S.property).2; omega⟩ : Fin 4)=r :=
      Fin.ext (Finset.mem_powersetCard.mp S.property).2
    apply Sigma.ext h
    apply (Subtype.heq_iff_coe_eq (fun X : Finset Nat => by simp [SizedSupport,Finset.mem_powersetCard,(Finset.mem_powersetCard.mp S.property).2])).mpr
    rfl

theorem size_card (n r : Nat) (hn : 0<n) : Fintype.card (SizedSupport n r)=(n-1).choose r := by
  change Fintype.card {S : Finset Nat // S∈((Finset.range n).erase 0).powersetCard r} = _
  rw [Fintype.card_coe]
  exact support_choice_count n r hn

theorem normalized_by_rank (n : Nat) (hn : 3≤n) :
    (A396659Trail.T n (n*n-2):ℚ)/((n.factorial:ℚ)^n) =
      ∑ r : Fin 4, ((n-1).choose r.val:ℚ)*totalPattern n (standardSupport r.val) := by
  rw [normalized_pattern_sum n hn]
  have h := Fintype.sum_equiv (supportRankEquiv n) (fun S => totalPattern n S.val)
    (fun P : Σ r : Fin 4, SizedSupport n r.val => totalPattern n P.2.val) (fun S => rfl)
  rw [h,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  have H (S : SizedSupport n r.val) : totalPattern n S.val=totalPattern n (standardSupport r.val) := by
    apply totalPattern_eq
    · rw [standardSupport_card]
      exact (Finset.mem_powersetCard.mp S.property).2
    · intro h0
      exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp S.property).1 h0)).1 rfl
    · exact standardSupport_nozero _
  simp_rw [H,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,size_card n r.val (by omega)]

#print axioms normalized_by_rank
end A396659Counting
