import Shapes
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace A396659
def ordered : List Shape := arcs.flatMap fun a => arcs.flatMap fun b => arcs.map fun c => [a,b,c]
theorem ordered_cover : (ordered.filter (fun a => admissible a && decide a.Nodup)).all
    (fun a => (representatives.filter (sameOrbit a)).length == 1) = true := by decide
#print axioms ordered_cover
end A396659
