import RawCases
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace A396659Counting
open scoped BigOperators
def cases0 : List Raw := []
theorem raw_catalog_0 : (cases0.toFinset.image rawSet) = catalog 0 := by decide
theorem raw_unique_0 : ((cases0.map rawSet).Nodup) := by decide
def cases1 : List Raw := [((0, 0),(0, 1),(1, 0),0),((0, 0),(1, 0),(1, 1),1),((0, 1),(1, 0),(1, 1),0)]
theorem raw_catalog_1 : (cases1.toFinset.image rawSet) = catalog 1 := by decide
theorem raw_unique_1 : ((cases1.map rawSet).Nodup) := by decide
def cases2 : List Raw := [((0, 0),(1, 0),(2, 1),2),((0, 0),(1, 0),(2, 2),1),((0, 0),(1, 1),(2, 0),2),((0, 0),(1, 1),(2, 2),0),((0, 0),(1, 2),(2, 0),1),((0, 0),(1, 2),(2, 1),0),((0, 1),(1, 0),(2, 0),2),((0, 1),(1, 0),(2, 2),0),((0, 1),(1, 2),(2, 0),0),((0, 2),(1, 0),(2, 0),1),((0, 2),(1, 0),(2, 1),0),((0, 2),(1, 1),(2, 0),0),((1, 0),(1, 1),(2, 1),2),((1, 0),(1, 1),(2, 2),1),((1, 0),(1, 2),(2, 1),1),((1, 0),(2, 1),(2, 2),2),((1, 1),(1, 2),(2, 0),1),((1, 1),(1, 2),(2, 1),0),((1, 1),(2, 0),(2, 2),2),((1, 2),(2, 0),(2, 1),2),((1, 2),(2, 0),(2, 2),1),((1, 2),(2, 1),(2, 2),0)]
theorem raw_catalog_2 : (cases2.toFinset.image rawSet) = catalog 2 := by decide
theorem raw_unique_2 : ((cases2.map rawSet).Nodup) := by decide
def cases3 : List Raw := [((1, 0),(2, 1),(3, 2),3),((1, 0),(2, 1),(3, 3),2),((1, 0),(2, 2),(3, 1),3),((1, 0),(2, 2),(3, 3),1),((1, 0),(2, 3),(3, 1),2),((1, 0),(2, 3),(3, 2),1),((1, 1),(2, 0),(3, 2),3),((1, 1),(2, 0),(3, 3),2),((1, 1),(2, 2),(3, 0),3),((1, 1),(2, 2),(3, 3),0),((1, 1),(2, 3),(3, 0),2),((1, 1),(2, 3),(3, 2),0),((1, 2),(2, 0),(3, 1),3),((1, 2),(2, 0),(3, 3),1),((1, 2),(2, 1),(3, 0),3),((1, 2),(2, 1),(3, 3),0),((1, 2),(2, 3),(3, 0),1),((1, 2),(2, 3),(3, 1),0),((1, 3),(2, 0),(3, 1),2),((1, 3),(2, 0),(3, 2),1),((1, 3),(2, 1),(3, 0),2),((1, 3),(2, 1),(3, 2),0),((1, 3),(2, 2),(3, 0),1),((1, 3),(2, 2),(3, 1),0)]
theorem raw_catalog_3 : (cases3.toFinset.image rawSet) = catalog 3 := by decide
theorem raw_unique_3 : ((cases3.map rawSet).Nodup) := by decide
def rawList (r : Nat) : List Raw := match r with
  | 0 => cases0
  | 1 => cases1
  | 2 => cases2
  | _ => cases3

theorem raw_catalog (r : Nat) (hr : r≤3) : ((rawList r).toFinset.image rawSet)=catalog r := by
  have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact raw_catalog_0
  · exact raw_catalog_1
  · exact raw_catalog_2
  · exact raw_catalog_3

theorem raw_unique (r : Nat) (hr : r≤3) : ((rawList r).map rawSet).Nodup := by
  have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact raw_unique_0
  · exact raw_unique_1
  · exact raw_unique_2
  · exact raw_unique_3

theorem rawSet_injOn (r : Nat) (hr : r≤3) : Set.InjOn rawSet (rawList r).toFinset := by
  apply Finset.card_image_iff.mp
  have H : ((rawList r).toFinset.image rawSet) = ((rawList r).map rawSet).toFinset := by
    ext p
    simp [Finset.mem_image]
  rw [H,List.toFinset_card_of_nodup (raw_unique r hr),List.toFinset_card_of_nodup ((raw_unique r hr).of_map rawSet),List.length_map]

def RawChoices (r : Nat) := {x : Raw // x∈(rawList r).toFinset}
instance rawChoicesFintype (r : Nat) : Fintype (RawChoices r) := Fintype.ofFinset _ (fun _ => Iff.rfl)

def rawToPattern (r : Nat) (hr : r≤3) (R : RawChoices r) : Pattern (standardSupport r) :=
  ⟨rawSet R.val,(finiteOK_iff r _).mp (by rw [←raw_catalog r hr]; exact Finset.mem_image.mpr ⟨R.val,R.property,rfl⟩)⟩

theorem rawToPattern_injective (r : Nat) (hr : r≤3) : Function.Injective (rawToPattern r hr) := by
  intro a b h
  apply Subtype.ext
  exact rawSet_injOn r hr a.property b.property (congrArg Subtype.val h)

theorem rawToPattern_surjective (r : Nat) (hr : r≤3) : Function.Surjective (rawToPattern r hr) := by
  intro P
  have hm := (finiteOK_iff r _).mpr P.property
  rw [←raw_catalog r hr] at hm
  obtain ⟨a,ha,h⟩ := Finset.mem_image.mp hm
  exact ⟨⟨a,ha⟩,Subtype.ext h⟩

noncomputable def rawPatternEquiv (r : Nat) (hr : r≤3) : RawChoices r ≃ Pattern (standardSupport r) :=
  Equiv.ofBijective _ ⟨rawToPattern_injective r hr,rawToPattern_surjective r hr⟩

theorem totalPattern_rawList (n r : Nat) (hr : r≤3) :
    totalPattern n (standardSupport r) = ∑ R ∈ (rawList r).toFinset, rawWeight n r R := by
  unfold totalPattern
  have h := Fintype.sum_equiv (rawPatternEquiv r hr) (fun R => rawWeight n r R.val) (patWeight n)
    (fun R => rawWeight_eq R.val (rawToPattern r hr R) rfl n)
  rw [←h]
  symm
  exact Finset.sum_subtype _ (fun _ => Iff.rfl) _

#print axioms totalPattern_rawList
#print axioms raw_catalog
end A396659Counting
