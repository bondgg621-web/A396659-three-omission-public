import Lean
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace A396659
abbrev Arc := Nat × Nat
abbrev Shape := List Arc
def labels : List Nat := [0,1,2,3]
def arcs : List Arc := labels.flatMap fun u => labels.map fun v => (u,v)
def triples (xs : List Arc) : List Shape :=
  match xs with
  | [] => []
  | a :: as => (as.flatMap fun b => (as.drop (as.idxOf b + 1)).map fun c => [a,b,c]) ++ triples as
def outDeg (a : Shape) (v : Nat) : Nat := (a.filter fun e => e.1 == v).length
def inDeg (a : Shape) (v : Nat) : Nat := (a.filter fun e => e.2 == v).length
def balanced (a : Shape) : Bool := labels.all fun v => outDeg a v == inDeg a v
def openAt (a : Shape) (t : Nat) : Bool :=
  labels.all fun v => outDeg a v + (if v == 0 then 1 else 0) ==
    inDeg a v + (if v == t then 1 else 0)
def admissible (a : Shape) : Bool := balanced a || [1,2,3].any (openAt a)
def perms : List (List Nat) := [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1]]
def rename (p : List Nat) (a : Shape) : Shape := a.map fun (u,v) => (p[u]!,p[v]!)
def sameSet (a b : Shape) : Bool := a.all (fun e => b.contains e) && b.all (fun e => a.contains e)
def sameOrbit (a b : Shape) : Bool := perms.any fun p => sameSet (rename p a) b
def representatives : List Shape := [
  [(0,0),(1,1),(2,2)], [(1,1),(2,2),(3,3)],
  [(0,0),(0,1),(1,0)], [(0,1),(1,0),(1,1)], [(0,1),(1,0),(2,2)],
  [(0,0),(1,2),(2,1)], [(1,1),(1,2),(2,1)], [(1,1),(2,3),(3,2)],
  [(0,1),(1,2),(2,0)], [(1,2),(2,3),(3,1)],
  [(1,0),(2,1),(3,2)], [(0,0),(1,0),(2,1)], [(1,0),(1,1),(2,1)],
  [(1,0),(2,1),(2,2)], [(1,0),(2,1),(3,3)], [(0,0),(1,0),(1,1)],
  [(0,0),(1,0),(2,2)], [(1,0),(1,1),(2,2)], [(1,0),(2,2),(3,3)],
  [(0,1),(1,0),(2,0)], [(1,0),(1,2),(2,1)], [(1,0),(2,3),(3,2)]]
theorem tripleCount : (triples arcs).length = 560 := by decide
theorem admissibleCount : ((triples arcs).filter admissible).length = 99 := by decide
theorem reprCount : representatives.length = 22 := by decide
theorem reprAdmissible : representatives.all admissible = true := by decide
theorem reprUniqueCover : ((triples arcs).filter admissible).all
    (fun a => (representatives.filter (sameOrbit a)).length == 1) = true := by decide
#print axioms tripleCount
#print axioms admissibleCount
#print axioms reprCount
#print axioms reprAdmissible
#print axioms reprUniqueCover
end A396659
