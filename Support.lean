import Lean
set_option warningAsError true
namespace A396659General
abbrev Arc := Nat × Nat
abbrev Shape := List Arc
def tails (A : Shape) : List Nat := A.map Prod.fst
def heads (A : Shape) : List Nat := A.map Prod.snd
def outD (A : Shape) (v : Nat) : Nat := (tails A).count v
def inD (A : Shape) (v : Nat) : Nat := (heads A).count v
def admissible (A : Shape) (t : Nat) : Prop := ∀ v, outD A v + (if v = 0 then 1 else 0) = inD A v + (if v = t then 1 else 0)
def appears (A : Shape) (v : Nat) : Prop := v ∈ tails A ++ heads A

theorem four_counts_bound (L : List Nat) (a b c d : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    L.count a + L.count b + L.count c + L.count d ≤ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    by_cases ha : x = a <;> by_cases hb : x = b <;>
      by_cases hc : x = c <;> by_cases hd : x = d <;>
      simp_all <;> omega

theorem count_at_least (A : Shape) (t v : Nat)
    (h : admissible A t) (hv : v ≠ 0) (ha : appears A v) :
    2 ≤ (tails A ++ heads A).count v + (if v = t then 1 else 0) := by
  have hp : 0 < (tails A ++ heads A).count v := List.count_pos_iff.mpr ha
  have hb := h v
  simp only [hv, if_false, Nat.add_zero] at hb
  simp only [List.count_append, outD, inD] at hb hp ⊢
  split at hb <;> simp_all <;> omega

theorem no_four_nonstart (A : Shape) (t a b c d : Nat)
    (hlen : A.length = 3) (h : admissible A t)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : appears A a) (hb : appears A b) (hc : appears A c) (hd : appears A d) : False := by
  have h1 := count_at_least A t a h ha0 ha
  have h2 := count_at_least A t b h hb0 hb
  have h3 := count_at_least A t c h hc0 hc
  have h4 := count_at_least A t d h hd0 hd
  have H := four_counts_bound (tails A ++ heads A) a b c d hab hac had hbc hbd hcd
  simp [tails, heads, hlen] at H h1 h2 h3 h4
  -- At most one of the four distinct labels can be the open endpoint.
  by_cases hat : a = t <;> by_cases hbt : b = t <;>
    by_cases hct : c = t <;> by_cases hdt : d = t <;>
    simp_all <;> omega
def uniq : List Nat → List Nat
  | [] => []
  | x :: xs => let ys := uniq xs; if x ∈ ys then ys else x :: ys

theorem mem_uniq (L : List Nat) (x : Nat) : x ∈ uniq L ↔ x ∈ L := by
  induction L generalizing x with
  | nil => simp [uniq]
  | cons a as ih =>
    simp only [uniq]
    split
    · rename_i hh
      have hmem := ih a
      rw [ih x]
      constructor
      · exact List.mem_cons_of_mem a
      · intro hm
        rcases List.mem_cons.mp hm with he | hm
        · subst x; exact hmem.mp hh
        · exact hm
    · simp [List.mem_cons, ih]

theorem uniq_nodup (L : List Nat) : (uniq L).Nodup := by
  induction L with
  | nil => simp [uniq]
  | cons a as ih => simp only [uniq]; split <;> simp_all [List.nodup_cons]

def support (A : Shape) : List Nat := uniq ((tails A ++ heads A).filter (fun v => v != 0))

theorem mem_support (A : Shape) (v : Nat) : v ∈ support A ↔ appears A v ∧ v ≠ 0 := by
  simp only [support, mem_uniq, appears, List.mem_filter, bne_iff_ne, ne_eq]

theorem support_nodup (A : Shape) : (support A).Nodup := uniq_nodup _

theorem support_length_le (A : Shape) (t : Nat) (hlen : A.length = 3)
    (h : admissible A t) : (support A).length ≤ 3 := by
  have H := support_nodup A
  generalize e : support A = S at H ⊢
  cases S with
  | nil => simp
  | cons a S =>
    cases S with
    | nil => simp
    | cons b S =>
      cases S with
      | nil => simp
      | cons c S =>
        cases S with
        | nil => simp
        | cons d S =>
          have ha : a ∈ support A := by simp [e]
          have hb : b ∈ support A := by simp [e]
          have hc : c ∈ support A := by simp [e]
          have hd : d ∈ support A := by simp [e]
          have ⟨ha1,ha0⟩ := (mem_support A a).mp ha
          have ⟨hb1,hb0⟩ := (mem_support A b).mp hb
          have ⟨hc1,hc0⟩ := (mem_support A c).mp hc
          have ⟨hd1,hd0⟩ := (mem_support A d).mp hd
          simp only [List.nodup_cons, List.mem_cons, not_or] at H
          exact False.elim (no_four_nonstart A t a b c d hlen h ha0 hb0 hc0 hd0
            H.1.1 H.1.2.1 H.1.2.2.1 H.2.1.1 H.2.1.2.1 H.2.2.1.1 ha1 hb1 hc1 hd1)

theorem idx_injective (S : List Nat) (x y : Nat) (hx : x ∈ S) (hy : y ∈ S)
    (eq : S.idxOf x = S.idxOf y) : x = y := by
  induction S with
  | nil => simp at hx
  | cons a S ih =>
    rw [List.idxOf_cons, List.idxOf_cons] at eq
    by_cases hax : a = x
    · subst x
      by_cases hay : a = y
      · exact hay
      · have hf : (a == y) = false := by simp [hay]
        rw [hf] at eq
        simp at eq
    · by_cases hay : a = y
      · subst y
        have hf : (a == x) = false := by simp [hax]
        rw [hf] at eq
        simp at eq
      · have hx' : x ∈ S := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
        have hy' : y ∈ S := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
        have hfx : (a == x) = false := by simp [hax]
        have hfy : (a == y) = false := by simp [hay]
        rw [hfx,hfy] at eq
        simp at eq
        exact ih hx' hy' eq

def relabel (A : Shape) (v : Nat) : Nat := if v = 0 then 0 else (support A).idxOf v + 1

theorem relabel_bound (A : Shape) (t v : Nat) (hlen : A.length = 3)
    (h : admissible A t) (hv : appears A v ∨ v = 0) : relabel A v ≤ 3 := by
  unfold relabel
  split
  · omega
  · have hm : v ∈ support A := (mem_support A v).mpr ⟨hv.resolve_right (by assumption), by assumption⟩
    have H := List.idxOf_lt_length hm
    have H2 := support_length_le A t hlen h
    omega

theorem relabel_injective (A : Shape) (v w : Nat) (hv : appears A v ∨ v = 0)
    (hw : appears A w ∨ w = 0) (he : relabel A v = relabel A w) : v = w := by
  unfold relabel at he
  by_cases hv0 : v = 0
  · by_cases hw0 : w = 0
    · exact hv0.trans hw0.symm
    · simp [hv0, hw0] at he
  · by_cases hw0 : w = 0
    · simp [hv0, hw0] at he
    · simp [hv0, hw0] at he
      exact idx_injective (support A) v w ((mem_support A v).mpr ⟨hv.resolve_right hv0,hv0⟩)
        ((mem_support A w).mpr ⟨hw.resolve_right hw0,hw0⟩) he

def normalize (A : Shape) : Shape := A.map fun e => (relabel A e.1, relabel A e.2)

theorem tails_normalize (A : Shape) : tails (normalize A) = (tails A).map (relabel A) := by
  simp [tails, normalize, List.map_map, Function.comp_def]

theorem heads_normalize (A : Shape) : heads (normalize A) = (heads A).map (relabel A) := by
  simp [heads, normalize, List.map_map, Function.comp_def]

theorem count_map_inj (L : List Nat) (f : Nat → Nat) (v : Nat)
    (hinj : ∀ w ∈ L, f w = f v → w = v) : (L.map f).count (f v) = L.count v := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have H : f a = f v ↔ a = v := ⟨hinj a (by simp), fun he => congrArg f he⟩
    simp only [List.map_cons, List.count_cons, beq_iff_eq, H]
    rw [ih (fun w hw => hinj w (List.mem_cons_of_mem a hw))]

theorem degree_normalize (A : Shape) (v : Nat) (hv : appears A v ∨ v = 0) :
    outD (normalize A) (relabel A v) = outD A v ∧
    inD (normalize A) (relabel A v) = inD A v := by
  constructor
  · rw [outD, tails_normalize, outD]
    apply count_map_inj
    intro w hw he
    exact relabel_injective A w v (Or.inl (List.mem_append.mpr (Or.inl hw))) hv he
  · rw [inD, heads_normalize, inD]
    apply count_map_inj
    intro w hw he
    exact relabel_injective A w v (Or.inl (List.mem_append.mpr (Or.inr hw))) hv he

theorem endpoint_appears (A : Shape) (t : Nat) (h : admissible A t) : appears A t ∨ t = 0 := by
  by_cases ht : t = 0
  · exact Or.inr ht
  · left
    apply List.mem_append.mpr
    left
    apply List.count_pos_iff.mp
    have H := h t
    simp [ht, outD, inD] at H
    omega

theorem relabel_zero (A : Shape) (v : Nat) : relabel A v = 0 ↔ v = 0 := by
  by_cases h : v = 0 <;> simp [relabel, h]

theorem normalize_admissible (A : Shape) (t : Nat) (h : admissible A t) :
    admissible (normalize A) (relabel A t) := by
  intro w
  have ht := endpoint_appears A t h
  by_cases H : ∃ v, (appears A v ∨ v = 0) ∧ relabel A v = w
  · obtain ⟨v,hv,rfl⟩ := H
    obtain ⟨ho,hi⟩ := degree_normalize A v hv
    rw [ho,hi]
    have hv0 := relabel_zero A v
    have hvt : relabel A v = relabel A t ↔ v = t :=
      ⟨relabel_injective A v t hv ht, fun he => congrArg (relabel A) he⟩
    simp only [hv0,hvt]
    exact h v
  · have h0 : w ≠ 0 := by
      intro he; apply H; exact ⟨0, Or.inr rfl, by simp [relabel, he]⟩
    have hT : w ≠ relabel A t := by
      intro he; exact H ⟨t, ht, he.symm⟩
    have hOut : outD (normalize A) w = 0 := by
      rw [outD, tails_normalize, List.count_eq_zero]
      intro hm
      obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
      exact H ⟨v,Or.inl (List.mem_append.mpr (Or.inl hv)),he⟩
    have hIn : inD (normalize A) w = 0 := by
      rw [inD, heads_normalize, List.count_eq_zero]
      intro hm
      obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
      exact H ⟨v,Or.inl (List.mem_append.mpr (Or.inr hv)),he⟩
    simp [h0,hT,hOut,hIn]

theorem arc_appears (A : Shape) (e : Arc) (he : e ∈ A) : appears A e.1 ∧ appears A e.2 := by
  constructor
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨e,he,rfl⟩))
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,he,rfl⟩))

theorem normalize_bounds (A : Shape) (t : Nat) (hlen : A.length = 3)
    (h : admissible A t) (e : Arc) (he : e ∈ normalize A) : e.1 ≤ 3 ∧ e.2 ≤ 3 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
  obtain ⟨h1,h2⟩ := arc_appears A u hu
  exact ⟨relabel_bound A t u.1 hlen h (Or.inl h1), relabel_bound A t u.2 hlen h (Or.inl h2)⟩

theorem normalize_nodup (A : Shape) (h : A.Nodup) : (normalize A).Nodup := by
  unfold normalize
  rw [List.Nodup, List.pairwise_map]
  apply List.Pairwise.imp_mem.mpr
  apply List.Pairwise.imp (l := A) _ h
  intro a b hab ha hb he
  obtain ⟨ha1,ha2⟩ := arc_appears A a ha
  obtain ⟨hb1,hb2⟩ := arc_appears A b hb
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  have hf := relabel_injective A a.1 b.1 (Or.inl ha1) (Or.inl hb1) he1
  have hs := relabel_injective A a.2 b.2 (Or.inl ha2) (Or.inl hb2) he2
  exact hab (Prod.ext hf hs)

#print axioms four_counts_bound
#print axioms count_at_least
#print axioms no_four_nonstart
#print axioms support_length_le
#print axioms relabel_bound
#print axioms relabel_injective
#print axioms normalize_admissible
#print axioms normalize_bounds
#print axioms normalize_nodup
end A396659General
