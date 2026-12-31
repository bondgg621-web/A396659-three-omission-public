import StatePattern
set_option warningAsError true
namespace A396659Counting
open A396659General Matrix
open scoped BigOperators

noncomputable def patArc {S : Finset Nat} (P : Pattern S) (i : Fin 3) : Arc :=
    ((Finset.equivFinOfCardEq P.property.1).symm i).val
noncomputable def patDet {S : Finset Nat} (n : Nat) (P : Pattern S) : ℚ :=
    ((1 : Matrix (Fin 3) (Fin 3) ℚ) - (n:ℚ)⁻¹ • kernel3 P.val.2 (patArc P)).det
noncomputable def patTail {S : Finset Nat} (P : Pattern S) (v : Nat) := outD P.val.1.toList v
noncomputable def patWeight {S : Finset Nat} (n : Nat) (P : Pattern S) : ℚ :=
    patDet n P * ((n:ℚ) - (patTail P P.val.2:ℚ))^2 /
      ((n:ℚ)^2 * ∏ v ∈ insert 0 S, dropFactor n (patTail P v))

theorem patArc_mem {S : Finset Nat} (P : Pattern S) (i : Fin 3) : patArc P i∈P.val.1 :=
  ((Finset.equivFinOfCardEq P.property.1).symm i).property

theorem patTail_transport {S T : Finset Nat} (P : Pattern S) (f : Nat → Nat)
    (hf : ∀ a b, a∈insert 0 S → b∈insert 0 S → f a=f b → a=b)
    (h0 : f 0=0) (hmap : ∀ a∈S, f a∈T) (hsurj : ∀ b∈T, ∃ a∈S, f a=b)
    (v : Nat) (hv : v∈insert 0 S) :
    patTail (mapPattern S T f hf h0 hmap hsurj P) (f v) = patTail P v := by
  have h := image_arc_perm P.val.1 f (fun x => x∈insert 0 S) hf P.property.2.1
  have hd := relabel_degrees P.val.1.toList f (fun x => x∈insert 0 S) hf
    (fun e he => P.property.2.1 e (Finset.mem_toList.mp he)) v hv
  exact ((h.map Prod.fst).count_eq (f v)).trans hd.1

theorem patArc_transport {S T : Finset Nat} (P : Pattern S) (f : Nat → Nat)
    (hf : ∀ a b, a∈insert 0 S → b∈insert 0 S → f a=f b → a=b)
    (h0 : f 0=0) (hmap : ∀ a∈S, f a∈T) (hsurj : ∀ b∈T, ∃ a∈S, f a=b) :
    ∃ p : Equiv.Perm (Fin 3), patArc (mapPattern S T f hf h0 hmap hsurj P) = fun i => mapArc f (patArc P (p i)) := by
  let Q := mapPattern S T f hf h0 hmap hsurj P
  let g : {e // e∈P.val.1} → {e // e∈Q.val.1} :=
    fun e => ⟨mapArc f e.val,Finset.mem_image.mpr ⟨e.val,e.property,rfl⟩⟩
  have hi : Function.Injective g := by
    intro a b h
    have H := congrArg Subtype.val h
    apply Subtype.ext
    exact Prod.ext (hf _ _ (P.property.2.1 a.val a.property).1 (P.property.2.1 b.val b.property).1 (congrArg Prod.fst H))
      (hf _ _ (P.property.2.1 a.val a.property).2 (P.property.2.1 b.val b.property).2 (congrArg Prod.snd H))
  have hs : Function.Surjective g := by
    intro b
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp b.property
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩
  let G := Equiv.ofBijective g ⟨hi,hs⟩
  let ep := Finset.equivFinOfCardEq P.property.1
  let eq := Finset.equivFinOfCardEq Q.property.1
  let p := eq.symm.trans (G.symm.trans ep)
  refine ⟨p,?_⟩
  funext i
  change (eq.symm i).val=mapArc f ((ep.symm (ep (G.symm (eq.symm i)))).val)
  rw [Equiv.symm_apply_apply]
  have H := congrArg Subtype.val (G.apply_symm_apply (eq.symm i))
  exact H.symm

theorem patDet_transport {S T : Finset Nat} (n : Nat) (P : Pattern S) (f : Nat → Nat)
    (hf : ∀ a b, a∈insert 0 S → b∈insert 0 S → f a=f b → a=b)
    (h0 : f 0=0) (hmap : ∀ a∈S, f a∈T) (hsurj : ∀ b∈T, ∃ a∈S, f a=b) :
    patDet n (mapPattern S T f hf h0 hmap hsurj P)=patDet n P := by
  obtain ⟨p,hp⟩ := patArc_transport P f hf h0 hmap hsurj
  unfold patDet
  rw [hp]
  change ((1 : Matrix (Fin 3) (Fin 3) ℚ) - (n:ℚ)⁻¹ • kernel3 (f P.val.2) (fun i => (f (patArc P (p i)).1,f (patArc P (p i)).2))).det = _
  have K := kernel_local_relabel f (fun v => v∈insert 0 S) hf P.val.2 P.property.2.2.2.1 (patArc P ∘ p)
    (fun i => P.property.2.1 _ (patArc_mem P (p i)))
  change kernel3 (f P.val.2) (fun i => (f (patArc P (p i)).1,f (patArc P (p i)).2)) = _ at K
  rw [K]
  exact kernel_det_reorder _ _ _ _

theorem patWeight_transport {S T : Finset Nat} (n : Nat) (P : Pattern S) (f : Nat → Nat)
    (hf : ∀ a b, a∈insert 0 S → b∈insert 0 S → f a=f b → a=b)
    (h0 : f 0=0) (hmap : ∀ a∈S, f a∈T) (hsurj : ∀ b∈T, ∃ a∈S, f a=b) :
    patWeight n (mapPattern S T f hf h0 hmap hsurj P)=patWeight n P := by
  unfold patWeight
  rw [patDet_transport n P f hf h0 hmap hsurj]
  change patDet n P * ((n:ℚ)- (patTail (mapPattern S T f hf h0 hmap hsurj P) (f P.val.2):ℚ))^2 / _ = _
  rw [patTail_transport P f hf h0 hmap hsurj P.val.2 P.property.2.2.2.1]
  congr 1
  congr 1
  symm
  apply Finset.prod_bij (fun v _ => f v)
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · simp [h0]
    · exact Finset.mem_insert_of_mem (hmap _ hv)
  · intro a ha b hb h
    exact hf a b ha hb h
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact ⟨0,by simp,h0⟩
    · obtain ⟨a,ha,h⟩ := hsurj b hb
      exact ⟨a,Finset.mem_insert_of_mem ha,h⟩
  · intro v hv
    rw [patTail_transport P f hf h0 hmap hsurj v hv]

#print axioms patWeight_transport
end A396659Counting
