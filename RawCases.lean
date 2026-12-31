import FiniteCatalog
import Mathlib.Data.Matrix.Notation
set_option warningAsError true
namespace A396659Counting
open A396659General Matrix
open scoped BigOperators

abbrev Raw := Arc × Arc × Arc × Nat
def rawSet (R : Raw) : Finset Arc × Nat := ({R.1,R.2.1,R.2.2.1},R.2.2.2)
def rawTuple (R : Raw) : Fin 3 → Arc := ![R.1,R.2.1,R.2.2.1]

theorem tuple_mem_raw (R : Raw) (i : Fin 3) : rawTuple R i ∈ (rawSet R).1 := by
  have h : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with rfl|rfl|rfl
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem raw_surj (R : Raw) : Function.Surjective (fun i : Fin 3 => (⟨rawTuple R i,tuple_mem_raw R i⟩ : {e // e∈(rawSet R).1})) := by
  intro e
  have H := e.property
  change e.val∈({R.1,R.2.1,R.2.2.1}:Finset Arc) at H
  simp only [Finset.mem_insert,Finset.mem_singleton] at H
  rcases H with h|h|h
  · exact ⟨0,Subtype.ext h.symm⟩
  · exact ⟨1,Subtype.ext h.symm⟩
  · exact ⟨2,Subtype.ext h.symm⟩

theorem raw_det_eq {r : Nat} (R : Raw) (P : Pattern (standardSupport r)) (h : rawSet R=P.val) (n : Nat) :
    patDet n P = ((1 : Matrix (Fin 3) (Fin 3) ℚ) - (n:ℚ)⁻¹ • kernel3 R.2.2.2 (rawTuple R)).det := by
  have he : (rawSet R).1.card=3 := by rw [h]; exact P.property.1
  let g : Fin 3 → {e // e∈P.val.1} := fun i => ⟨rawTuple R i,by rw [←h]; exact tuple_mem_raw R i⟩
  have hs : Function.Surjective g := by
    intro e
    let e' : {x // x∈(rawSet R).1} := ⟨e.val,by rw [h]; exact e.property⟩
    obtain ⟨i,hi⟩ := raw_surj R e'
    refine ⟨i,?_⟩
    apply Subtype.ext
    change rawTuple R i=e.val
    simpa [e'] using congrArg (fun x : {e // e∈(rawSet R).1} => x.val) hi
  have hi : Function.Injective g := by
    exact ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hs,by rw [Fintype.card_fin,Fintype.card_coe,P.property.1]⟩).1
  let G := Equiv.ofBijective g ⟨hi,hs⟩
  let p := (Finset.equivFinOfCardEq P.property.1).symm.trans G.symm
  have H : patArc P = rawTuple R ∘ p := by
    funext i
    exact (congrArg Subtype.val (G.apply_symm_apply ((Finset.equivFinOfCardEq P.property.1).symm i))).symm
  unfold patDet
  rw [H,←h,kernel_det_reorder]
  rfl

def rawK (R : Raw) (a b : Arc) : ℚ :=
  if b.1=R.2.2.2 then 0 else
      (if a.1=R.2.2.2 then 0 else (if a.1=b.1 then 1 else 0)+1) -
      (if a.2=R.2.2.2 then 0 else (if a.2=b.1 then 1 else 0)+1)

def rawDet (R : Raw) (x : ℚ) : ℚ :=
  let a := R.1; let b := R.2.1; let c := R.2.2.1
  let A := 1-x*rawK R a a; let B := -x*rawK R a b; let C := -x*rawK R a c
  let D := -x*rawK R b a; let E := 1-x*rawK R b b; let F := -x*rawK R b c
  let G := -x*rawK R c a; let H := -x*rawK R c b; let I := 1-x*rawK R c c
  A*E*I-A*F*H-B*D*I+B*F*G+C*D*H-C*E*G

theorem rawDet_eq (R : Raw) (x : ℚ) : rawDet R x = ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 R.2.2.2 (rawTuple R)).det := by
  have e0 : rawTuple R 0=R.1 := rfl
  have e1 : rawTuple R 1=R.2.1 := rfl
  have e2 : rawTuple R 2=R.2.2.1 := rfl
  rw [Matrix.det_fin_three]
  simp only [rawDet,rawK,kernel3,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,e0,e1,e2,
    Matrix.one_apply_eq,Matrix.one_apply_ne (by decide : (0:Fin 3)≠1),Matrix.one_apply_ne (by decide : (0:Fin 3)≠2),
    Matrix.one_apply_ne (by decide : (1:Fin 3)≠0),Matrix.one_apply_ne (by decide : (1:Fin 3)≠2),
    Matrix.one_apply_ne (by decide : (2:Fin 3)≠0),Matrix.one_apply_ne (by decide : (2:Fin 3)≠1)]
  ring

def rawWeight (n r : Nat) (R : Raw) : ℚ :=
  rawDet R (n:ℚ)⁻¹*((n:ℚ)-(finOut (rawSet R).1 R.2.2.2:ℚ))^2 /
    ((n:ℚ)^2 * ∏ v ∈ Finset.range (r+1), dropFactor n (finOut (rawSet R).1 v))

theorem rawWeight_eq {r : Nat} (R : Raw) (P : Pattern (standardSupport r)) (h : rawSet R=P.val) (n : Nat) :
    rawWeight n r R=patWeight n P := by
  unfold rawWeight patWeight
  rw [rawDet_eq,← raw_det_eq R P h n, h]
  simp only [finOut_eq,patTail]
  rw [show R.2.2.2=P.val.2 from congrArg Prod.snd h]
  congr 1
  congr 1
  symm
  exact Finset.prod_congr (support_insert_range r) (fun _ _ => rfl)

#print axioms rawWeight_eq
end A396659Counting
