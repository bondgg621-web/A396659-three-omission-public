import SupportCount
set_option warningAsError true
namespace A396659Counting
open A396659General

def mapArc (f : Nat → Nat) (e : Arc) : Arc := (f e.1,f e.2)

theorem relabel_degrees (A : Shape) (f : Nat → Nat) (P : Nat → Prop)
    (hf : ∀ a b, P a → P b → f a=f b → a=b)
    (hA : ∀ e∈A, P e.1 ∧ P e.2) (v : Nat) (hv : P v) :
    outD (A.map (mapArc f)) (f v)=outD A v ∧
    inD (A.map (mapArc f)) (f v)=inD A v := by
  have HT : tails (A.map (mapArc f))=(tails A).map f := by simp [tails,List.map_map,mapArc,Function.comp_def]
  have HI : heads (A.map (mapArc f))=(heads A).map f := by simp [heads,List.map_map,mapArc,Function.comp_def]
  unfold outD inD
  rw [HT,HI]
  constructor
  · apply count_map_inj
    intro a ha he
    obtain ⟨e,heA,rfl⟩ := List.mem_map.mp ha
    exact hf _ _ (hA e heA).1 hv he
  · apply count_map_inj
    intro a ha he
    obtain ⟨e,heA,rfl⟩ := List.mem_map.mp ha
    exact hf _ _ (hA e heA).2 hv he

theorem relabel_admissible (A : Shape) (t : Nat) (f : Nat → Nat)
    (P : Nat → Prop) (hf : ∀ a b, P a → P b → f a=f b → a=b)
    (hA : ∀ e∈A, P e.1 ∧ P e.2) (h0 : P 0) (ht : P t)
    (hf0 : f 0=0) (h : admissible A t) :
    admissible (A.map (mapArc f)) (f t) := by
  intro v
  by_cases hv : ∃ a, P a ∧ f a=v
  · obtain ⟨a,ha,rfl⟩ := hv
    have he := relabel_degrees A f P hf hA a ha
    have h0iff : f a=0 ↔ a=0 := ⟨fun h => hf _ _ ha h0 (h.trans hf0.symm),fun h => (congrArg f h).trans hf0⟩
    have htiff : f a=f t ↔ a=t := ⟨hf _ _ ha ht,congrArg f⟩
    rw [he.1,he.2]
    simp only [h0iff,htiff]
    exact h a
  · have hn0 : v≠0 := fun hv0 => hv ⟨0,h0,hf0.trans hv0.symm⟩
    have hnt : v≠f t := fun hvt => hv ⟨t,ht,hvt.symm⟩
    have hntail : v∉tails (A.map (mapArc f)) := by
      intro hm
      obtain ⟨e,he,heq⟩ := List.mem_map.mp hm
      obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
      exact hv ⟨e'.1,(hA e' he').1,heq⟩
    have hnhead : v∉heads (A.map (mapArc f)) := by
      intro hm
      obtain ⟨e,he,heq⟩ := List.mem_map.mp hm
      obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
      exact hv ⟨e'.2,(hA e' he').2,heq⟩
    simp [outD,inD,List.count_eq_zero_of_not_mem hntail,List.count_eq_zero_of_not_mem hnhead,hn0,hnt]

theorem relabel_nodup (A : Shape) (f : Nat → Nat) (P : Nat → Prop)
    (hf : ∀ a b, P a → P b → f a=f b → a=b)
    (hA : ∀ e∈A, P e.1 ∧ P e.2) (hn : A.Nodup) :
    (A.map (mapArc f)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_mem.mpr
  apply List.Pairwise.imp (l := A) _ hn
  intro a b hab ha hb h
  exact hab (Prod.ext (hf _ _ (hA a ha).1 (hA b hb).1 (congrArg Prod.fst h)) (hf _ _ (hA a ha).2 (hA b hb).2 (congrArg Prod.snd h)))
#print axioms relabel_degrees
#print axioms relabel_admissible
end A396659Counting
