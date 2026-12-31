import Lake
open Lake DSL
package a396659 where
  moreLeanArgs := #["-DwarningAsError=true"]
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.19.0"
@[default_target]
lean_lib A396659Formal where
  roots := #[`ActualWeight,`Algebra,`AllTreesCounting,`Bridge,`Collision,`CountDetBridge,`Degrees,`DirectedTreePort,`FactorialWeight,`FinalAlgebra,`FiniteCatalog,`FixedCollisionCounting,`Greedy,`KernelSymmetry,`LastExit,`LowRank,`MainTheorem,`MissingMatrix,`MissingSum,`NormalizeKernel,`OrbitData,`Ordered,`Partition,`PatternSum,`PatternTransport,`PatternWeight,`QueueCounting,`RankEvaluation,`RawCases,`RawList,`RelabelPattern,`Residual,`RowBridge,`ShapeDet,`Shapes,`StatePattern,`Support,`SupportCount,`TableAlgebra,`Target,`TrailCounting,`TreeBridge]
