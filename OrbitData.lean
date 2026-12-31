import Shapes
set_option warningAsError true
set_option maxRecDepth 100000
namespace A396659

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a::as => if x≤a then x::a::as else a::ins x as
def sort : List Nat → List Nat
  | [] => []
  | a::as => ins a (sort as)
def code (A : Shape) : List Nat := sort (A.map fun e => e.1*4+e.2)
def uniqueKeys : List (List Nat) → List (List Nat)
  | [] => []
  | a::as => let R := uniqueKeys as; if R.contains a then R else a::R
def supportRank (A : Shape) : Nat := A.foldl (fun r e => max r (max e.1 e.2)) 0

def orbitKeys (A : Shape) : List (List Nat) :=
  ((perms.map fun p => rename p A).filter (fun B => B.all fun e => e.1≤supportRank A && e.2≤supportRank A)).map code

def orbitMultiplicity (A : Shape) : Nat := (uniqueKeys (orbitKeys A)).length

def endpoint (A : Shape) : Nat := if balanced A then 0 else ([1,2,3].find? (openAt A)).getD 0

def rowData (A : Shape) : Nat × Nat × Nat × List Nat :=
  (supportRank A, orbitMultiplicity A, endpoint A, labels.map (outDeg A))

def expected : List (Nat × Nat × Nat × List Nat) := [
 (2,1,0,[1,1,1,0]),(3,1,0,[0,1,1,1]),
 (1,1,0,[2,1,0,0]),(1,1,0,[1,2,0,0]),(2,2,0,[1,1,1,0]),
 (2,1,0,[1,1,1,0]),(2,2,0,[0,2,1,0]),(3,3,0,[0,1,1,1]),
 (2,2,0,[1,1,1,0]),(3,2,0,[0,1,1,1]),
 (3,6,3,[0,1,1,1]),(2,2,2,[1,1,1,0]),(2,2,2,[0,2,1,0]),
 (2,2,2,[0,1,2,0]),(3,6,2,[0,1,1,1]),(1,1,1,[1,2,0,0]),
 (2,2,1,[1,1,1,0]),(2,2,1,[0,2,1,0]),(3,3,1,[0,1,1,1]),
 (2,2,2,[1,1,1,0]),(2,2,1,[0,2,1,0]),(3,3,1,[0,1,1,1])]

theorem row_data_check : representatives.map rowData = expected := by decide
#print axioms row_data_check
end A396659
