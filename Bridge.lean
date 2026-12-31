import Ordered
import Support
set_option warningAsError true
namespace A396659General

theorem outD_eq (A : Shape) (v : Nat) : outD A v = A396659.outDeg A v := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    unfold outD tails A396659.outDeg at *
    simp only [List.map_cons, List.count_cons, List.filter_cons]
    split <;> simp_all <;> omega

theorem inD_eq (A : Shape) (v : Nat) : inD A v = A396659.inDeg A v := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    unfold inD heads A396659.inDeg at *
    simp only [List.map_cons, List.count_cons, List.filter_cons]
    split <;> simp_all <;> omega

theorem label_mem (v : Nat) (h : v ≤ 3) : v ∈ A396659.labels := by
  simp [A396659.labels]; omega

theorem arc_mem (e : Arc) (h : e.1 ≤ 3 ∧ e.2 ≤ 3) : e ∈ A396659.arcs := by
  apply List.mem_flatMap.mpr
  exact ⟨e.1, label_mem e.1 h.1, List.mem_map.mpr ⟨e.2,label_mem e.2 h.2,Prod.eta _⟩⟩

theorem mem_ordered (A : Shape) (hlen : A.length = 3) (h : ∀ e ∈ A, e ∈ A396659.arcs) : A ∈ A396659.ordered := by
  cases A with
  | nil => simp at hlen
  | cons a A =>
    cases A with
    | nil => simp at hlen
    | cons b A =>
      cases A with
      | nil => simp at hlen
      | cons c A =>
        have H : A = [] := by cases A <;> simp_all
        subst A
        apply List.mem_flatMap.mpr
        refine ⟨a,h a (by simp),?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨b,h b (by simp),?_⟩
        exact List.mem_map.mpr ⟨c,h c (by simp),rfl⟩

theorem admissible_bool (A : Shape) (t : Nat) (ht : t ≤ 3) (h : admissible A t) :
    A396659.admissible A = true := by
  by_cases hz : t = 0
  · subst t
    have H : A396659.balanced A = true := by
      apply List.all_eq_true.mpr
      intro v hv
      have he := h v
      rw [outD_eq, inD_eq] at he
      simp only [beq_iff_eq]
      omega
    simp [A396659.admissible,H]
  · have H : A396659.openAt A t = true := by
      apply List.all_eq_true.mpr
      intro v hv
      have he := h v
      rw [outD_eq, inD_eq] at he
      simp [he]
    have hm : t ∈ ([1,2,3] : List Nat) := by simp; omega
    have H2 : [1,2,3].any (A396659.openAt A) = true := List.any_eq_true.mpr ⟨t,hm,H⟩
    simp [A396659.admissible,H2]

theorem normalized_unique_catalog (A : Shape) (t : Nat) (hlen : A.length = 3)
    (hn : A.Nodup) (ha : admissible A t) :
    (A396659.representatives.filter (A396659.sameOrbit (normalize A))).length = 1 := by
  have Hmem : normalize A ∈ A396659.ordered := mem_ordered _ (by simp [normalize,hlen])
    (fun e he => arc_mem e (normalize_bounds A t hlen ha e he))
  have Hn := normalize_nodup A hn
  have ht := relabel_bound A t t hlen ha (endpoint_appears A t ha)
  have Had := admissible_bool _ _ ht (normalize_admissible A t ha)
  have Hfiltered : normalize A ∈ A396659.ordered.filter (fun a => A396659.admissible a && decide a.Nodup) :=
    List.mem_filter.mpr ⟨Hmem, by simp [Had,Hn]⟩
  have H := List.all_eq_true.mp A396659.ordered_cover _ Hfiltered
  simpa using H
#print axioms normalized_unique_catalog
end A396659General
