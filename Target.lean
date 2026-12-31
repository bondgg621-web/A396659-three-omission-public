import Collision
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace A396659Trail

def prefixes (n : Nat) : Nat → Nat → List Arc → List (List Arc)
  | 0,_,_ => [[]]
  | fuel+1,s,used => (List.range n).flatMap fun w =>
      if (s,w) ∈ used then [] else
        (prefixes n fuel w ((s,w)::used)).map fun U => (s,w)::U

def validPrefix (n fuel s : Nat) (used U : List Arc) : Prop :=
  U.length=fuel ∧ U.Nodup ∧ (∀ e∈U, e.2<n ∧ e∉used) ∧ ∃ t, Walk s U t

theorem prefixes_exact (n fuel s : Nat) (used U : List Arc) :
    U ∈ prefixes n fuel s used ↔ validPrefix n fuel s used U := by
  induction fuel generalizing s used U with
  | zero =>
    constructor
    · intro hm
      have he : U=[] := by simpa [prefixes] using hm
      subst U
      exact ⟨rfl,by simp,by simp,s,Walk.nil s⟩
    · intro h
      have he : U=[] := by cases U <;> simp_all [validPrefix]
      simp [prefixes,he]
  | succ fuel ih =>
    constructor
    · intro hm
      obtain ⟨w,hw,hr⟩ := List.mem_flatMap.mp hm
      by_cases he : (s,w) ∈ used
      · simp [he] at hr
      · rw [if_neg he] at hr
        obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hr
        obtain ⟨hl,hnd,hvalid,t,hwalk⟩ := (ih w ((s,w)::used) V).mp hV
        have hnot : (s,w) ∉ V := by
          intro hc
          exact (hvalid (s,w) hc).2 (by simp)
        refine ⟨by simp [hl],List.nodup_cons.mpr ⟨hnot,hnd⟩,?_,t,Walk.cons hwalk⟩
        intro e hmem
        rcases List.mem_cons.mp hmem with rfl | hh
        · exact ⟨List.mem_range.mp hw,he⟩
        · exact ⟨(hvalid e hh).1,fun h => (hvalid e hh).2 (List.mem_cons_of_mem _ h)⟩
    · rintro ⟨hl,hnd,hvalid,t,hwalk⟩
      cases hwalk with
      | nil => simp at hl
      | @cons s w t V hwalk =>
        have hhead := hvalid (s,w) (by simp)
        have ⟨hnot,hndV⟩ := List.nodup_cons.mp hnd
        have hV : V ∈ prefixes n fuel w ((s,w)::used) := by
          apply (ih _ _ _).mpr
          refine ⟨by simpa using hl,hndV,?_,t,hwalk⟩
          intro e he
          have H := hvalid e (List.mem_cons_of_mem _ he)
          refine ⟨H.1,?_⟩
          intro hm
          rcases List.mem_cons.mp hm with rfl | hh
          · exact hnot he
          · exact H.2 hh
        apply List.mem_flatMap.mpr
        refine ⟨w,List.mem_range.mpr hhead.1,?_⟩
        rw [if_neg hhead.2]
        exact List.mem_map.mpr ⟨V,hV,rfl⟩

def endpoint (s : Nat) : List Arc → Nat
  | [] => s
  | e::es => endpoint e.2 es

theorem endpoint_eq {s t : Nat} {U : List Arc} (h : Walk s U t) : endpoint s U=t := by
  induction h with
  | nil => rfl
  | cons h ih => exact ih

def allVisited (n : Nat) (U : List Arc) : Bool :=
  (List.range n).all fun v => v==0 || U.any (fun e => e.1==v || e.2==v)

def collisionWalks (n k : Nat) : List (List Arc) :=
  if k=0 then [] else (prefixes n (k-1) 0 []).flatMap fun U =>
    if allVisited n U then (outgoing U (endpoint 0 U)).map fun w => U++[(endpoint 0 U,w)] else []

def T (n k : Nat) : Nat := (collisionWalks n k).length

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

theorem allVisited_exact (n : Nat) (U : List Arc) : allVisited n U = true ↔ ∀ v, v<n → v=0 ∨ visited U v := by
  unfold allVisited visited
  rw [List.all_eq_true]
  constructor
  · intro H v hv
    have h := H v (List.mem_range.mpr hv)
    simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at h
    exact h
  · intro H v hv
    have h := H v (List.mem_range.mp hv)
    simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true]
    exact h

def validCollision (n k : Nat) (W : List Arc) : Prop := k≠0 ∧ ∃ U t w,
  W=U++[(t,w)] ∧ validPrefix n (k-1) 0 [] U ∧ Walk 0 U t ∧ (t,w)∈U ∧
    ∀ v, v<n → v=0 ∨ visited U v

theorem collisionWalks_exact (n k : Nat) (W : List Arc) :
    W ∈ collisionWalks n k ↔ validCollision n k W := by
  by_cases hk : k=0
  · simp [collisionWalks,validCollision,hk]
  · rw [collisionWalks,if_neg hk]
    unfold validCollision
    constructor
    · intro hm
      obtain ⟨U,hU,hfinish⟩ := List.mem_flatMap.mp hm
      obtain ⟨hl,hnd,hvalid,t,hw⟩ := (prefixes_exact n (k-1) 0 [] U).mp hU
      have ht := endpoint_eq hw
      by_cases hvisit : allVisited n U=true
      · rw [if_pos hvisit] at hfinish
        obtain ⟨w,hm,he⟩ := List.mem_map.mp hfinish
        refine ⟨hk,U,t,w,?_,⟨hl,hnd,hvalid,t,hw⟩,hw,?_,(allVisited_exact n U).mp hvisit⟩
        · simpa [ht] using he.symm
        · exact (repeat_choices U t w).mp (by simpa [ht] using hm)
      · simp [hvisit] at hfinish
    · rintro ⟨_,U,t,w,rfl,hvalid,hw,hrepeat,hvisit⟩
      apply List.mem_flatMap.mpr
      refine ⟨U,(prefixes_exact n (k-1) 0 [] U).mpr hvalid,?_⟩
      rw [if_pos ((allVisited_exact n U).mpr hvisit)]
      have ht := endpoint_eq hw
      exact List.mem_map.mpr ⟨w,by simpa [ht] using (repeat_choices U t w).mpr hrepeat,by simp [ht]⟩

theorem nodup_map_injective {α β : Type} (f : α → β) (L : List α) (h : L.Nodup)
    (hinj : ∀ a b, f a=f b → a=b) : (L.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact h.imp (fun hab he => hab (hinj _ _ he))

theorem nodup_flatMap_disjoint {α β : Type} (L : List α) (f : α → List β) (h : L.Nodup)
    (hn : ∀ a∈L, (f a).Nodup)
    (hd : ∀ a∈L, ∀ b∈L, a≠b → ∀ x∈f a, ∀ y∈f b, x≠y) : (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨hnot,hL⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
    refine ⟨hn a (by simp),?_,?_⟩
    · exact ih hL (fun b hb => hn b (List.mem_cons_of_mem _ hb))
        (fun b hb c hc hne => hd b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) hne)
    · intro x hx y hy
      obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
      have hab : a≠b := fun he => hnot (he ▸ hb)
      exact hd a (by simp) b (List.mem_cons_of_mem _ hb) hab x hx y hy

theorem prefixes_nodup (n fuel s : Nat) (used : List Arc) : (prefixes n fuel s used).Nodup := by
  induction fuel generalizing s used with
  | zero => simp [prefixes]
  | succ fuel ih =>
    unfold prefixes
    apply nodup_flatMap_disjoint _ _ List.nodup_range
    · intro a ha
      by_cases h : (s,a)∈used
      · simp [h]
      · rw [if_neg h]
        exact nodup_map_injective _ _ (ih _ _) (fun a b h => (List.cons.inj h).2)
    · intro a ha b hb hne x hx y hy he
      by_cases h1 : (s,a)∈used
      · simp [h1] at hx
      · by_cases h2 : (s,b)∈used
        · simp [h2] at hy
        · rw [if_neg h1] at hx
          rw [if_neg h2] at hy
          obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hx
          obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hy
          exact hne (congrArg Prod.snd (List.cons.inj he).1)

theorem outgoing_nodup (U : List Arc) (t : Nat) (h : U.Nodup) : (outgoing U t).Nodup := by
  induction U with
  | nil => simp [outgoing]
  | cons e U ih =>
    obtain ⟨hn,hU⟩ := List.nodup_cons.mp h
    rw [outgoing_cons]
    by_cases he : e.1=t
    · rw [if_pos he,List.nodup_cons]
      refine ⟨?_,ih hU⟩
      intro hm
      have H := (repeat_choices U t e.2).mp hm
      have heq : e=(t,e.2) := Prod.ext he rfl
      exact hn (heq ▸ H)
    · rw [if_neg he]; exact ih hU

theorem collisionWalks_nodup (n k : Nat) : (collisionWalks n k).Nodup := by
  unfold collisionWalks
  by_cases hk : k=0
  · simp [hk]
  · rw [if_neg hk]
    apply nodup_flatMap_disjoint _ _ (prefixes_nodup _ _ _ _)
    · intro U hu
      by_cases H : allVisited n U=true
      · rw [if_pos H]
        have hnd := ((prefixes_exact n (k-1) 0 [] U).mp hu).2.1
        apply nodup_map_injective _ _ (outgoing_nodup U _ hnd)
        intro a b he
        exact congrArg Prod.snd (last_split_unique U U _ _ he).2
      · simp [H]
    · intro U hu V hv hne a ha b hb he
      by_cases H1 : allVisited n U=true
      · by_cases H2 : allVisited n V=true
        · rw [if_pos H1] at ha
          rw [if_pos H2] at hb
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
          exact hne (last_split_unique U V _ _ he).1
        · simp [H2] at hb
      · simp [H1] at ha

-- Literal enumerator of the result, not an assumption or theorem.
def targetStatement : Prop := ∀ n : Nat, 3≤n →
  (T n (n*n-2) : Int)*n^2*(n-1) = (fact n : Int)^n*(4*(n:Int)^3-17*(n:Int)^2+25*n-13)

theorem three_value : T 3 7 = 204 := by decide
#print axioms prefixes_exact
#print axioms endpoint_eq
#print axioms three_value
#print axioms collisionWalks_exact
#print axioms collisionWalks_nodup
end A396659Trail
