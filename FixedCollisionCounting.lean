import AllTreesCounting
set_option warningAsError true
namespace A396659Counting
open A396659Trail

def RepeatAt {n : Nat} {F : List Arc} {s t : Fin n} (U : Euler F s t) := {w : Nat // w ∈ outgoing U.val t.val}

instance repeatFintype {n : Nat} {F : List Arc} {s t : Fin n} (U : Euler F s t) : Fintype (RepeatAt U) :=
  Fintype.ofFinset (outgoing U.val t.val).toFinset (by intro w; change w ∈ (outgoing U.val t.val).toFinset ↔ w∈outgoing U.val t.val; simp)

theorem repeat_card {n : Nat} {F : List Arc} {s t : Fin n} (hn : F.Nodup) (U : Euler F s t) :
    Fintype.card (RepeatAt U) = outD F t.val := by
  have hU := U.property.2.nodup_iff.mp hn
  have H : Fintype.card (RepeatAt U) = (outgoing U.val t.val).toFinset.card := Fintype.card_ofFinset _ (by intro w; change w∈(outgoing U.val t.val).toFinset ↔ w∈outgoing U.val t.val; simp)
  rw [H,List.toFinset_card_of_nodup (outgoing_nodup U.val t.val hU),outgoing_length]
  exact ((U.property.2.map Prod.fst).count_eq t.val).symm

def FixedCollision {n : Nat} (F : List Arc) (s t : Fin n) := {W : List Arc //
    ∃ U w, Walk s.val U t.val ∧ F.Perm U ∧ (t.val,w)∈U ∧ W=U++[(t.val,w)]}

def appendRepeat {n : Nat} (F : List Arc) (s t : Fin n) (X : Σ U : Euler F s t, RepeatAt U) : FixedCollision F s t :=
  ⟨X.1.val++[(t.val,X.2.val)],X.1.val,X.2.val,X.1.property.1,X.1.property.2,(repeat_choices _ _ _).mp X.2.property,rfl⟩

noncomputable def repeatEquiv {n : Nat} (F : List Arc) (s t : Fin n) :
    (Σ U : Euler F s t, RepeatAt U) ≃ FixedCollision F s t := by
  apply Equiv.ofBijective (appendRepeat F s t)
  constructor
  · intro ⟨U,u⟩ ⟨V,v⟩ he
    have H := last_split_unique U.val V.val _ _ (congrArg Subtype.val he)
    have huv : U=V := Subtype.ext H.1
    subst V
    have hw : u=v := Subtype.ext (congrArg Prod.snd H.2)
    subst v; rfl
  · intro W
    obtain ⟨U,w,hw,hperm,hm,he⟩ := W.property
    refine ⟨⟨⟨U,hw,hperm⟩,⟨w,(repeat_choices _ _ _).mpr hm⟩⟩,Subtype.ext ?_⟩
    exact he.symm

noncomputable instance fixedCollisionFintype {n : Nat} (F : List Arc) (s t : Fin n) : Fintype (FixedCollision F s t) :=
  Fintype.ofEquiv _ (repeatEquiv F s t)

theorem fixedCollision_card {n : Nat} (F : List Arc) (s t : Fin n) (hn : F.Nodup)
    (hb : ∀ e∈F,e.2<n) (htail : ∀ e∈F,e.1<n) (hpos : ∀ v : Fin n, 0<outD F v.val)
    (hf : flow F s.val t.val) : Fintype.card (FixedCollision F s t) = Fintype.card (TreeFor F t) *
      (∏ v : Fin n, if v=t then (outD F v.val).factorial else (outD F v.val-1).factorial) * outD F t.val := by
  rw [← Fintype.card_congr (repeatEquiv F s t),Fintype.card_sigma]
  rw [Finset.sum_congr rfl (fun U _ => repeat_card hn U)]
  simp [Finset.sum_const,Nat.nsmul_eq_mul,euler_count_by_trees F s t hn hb htail hpos hf]

#print axioms fixedCollision_card
end A396659Counting
