# A396659 — three omitted arcs proof package

This repository is a verification draft for the proposed closed form at OEIS A396659. It contains AI-assisted research material. The repository does not claim that the result has received human review, establishes priority, has been accepted by OEIS or a journal, or is a world-first proof. The owner must perform a separate mathematical, authorship, and disclosure review.

## Theorem and correspondence to OEIS A396659

[`OEIS A396659`](https://oeis.org/A396659) counts ordered edge-collision walks from a fixed vertex on the complete directed graph with self-loops: consecutive edges are contiguous, the first `k-1` edges are distinct, the final edge repeats one of them, and all vertices are visited. This project formalizes that definition through `validCollision` and the literal enumerator `T` in `Target.lean`.

For all integers `n ≥ 3`, the proposed closed form is

```text
T(n,n²−2) = (n!)^n (4n³−17n²+25n−13)/(n²(n−1)).
```

`MainTheorem.lean` proves `A396659Counting.A396659_target`, the denominator-cleared integer equality, and `A396659Counting.A396659_closed_form`, the rational form. The formal proof is derived from the literal enumerator; the reported axiom dependencies are only `propext`, `Classical.choice`, and `Quot.sound`.

The formula gives `T(3,7)=204` and `T(4,14)=490752`, matching the corresponding entries in the current OEIS row. These checks do not replace review of the formalized definition or establish novelty.

## Verification

The package pins Lean 4.19.0 in `lean-toolchain`, pins Mathlib 4.19.0 in `lakefile.lean` and `lake-manifest.json`, and includes `Review.lean` for the final theorem and axiom report.

```sh
lake exe cache get
lake build
lake env lean Review.lean
```

GitHub Actions runs the same build and review on GitHub-hosted Ubuntu runners for pushes and pull requests. It also retrieves the public Mathlib build cache, rejects `sorry`, `admit`, `native_decide`, and source-level custom axioms, and runs an allowlisted axiom audit.

Formal verification is not a substitute for human review of the correspondence to OEIS, mathematical correctness, originality, authorship, or AI disclosure obligations.

## Proof route

* `Target`, `Collision`, `Partition`: literal enumeration, exact collision condition, and no duplicates.
* `LastExit`, `Greedy`, `Residual`, `TrailCounting`, `AllTreesCounting`, `FixedCollisionCounting`, `MissingSum`: last-exit arborescence and ordered-queue bijection.
* `DirectedTreePort`, `TreeBridge`, `LowRank`, `MissingMatrix`, `CountDetBridge`: directed matrix-tree theorem and determinant reduction.
* `FactorialWeight`, `StatePattern`, `PatternTransport`, `PatternWeight`, `PatternSum`: factorial normalization, label transport, and pattern sums.
* `FiniteCatalog`, `RawCases`, `RawList`, `RankEvaluation`: exhaustive finite pattern certification and symbolic evaluation.
* `FinalAlgebra`, `MainTheorem`: rank summation and the final theorem.

`PROOF.md` gives a human-readable structural derivation. The Lean chain is the formal verification artifact.

## AI participation and source credit

AI tools assisted with research exploration, proof drafting, code organization, and checking scripts. This statement is not a claim that AI performed human review or holds authorship. The repository owner remains responsible for independent verification and all publication decisions.

`DirectedTreePort.lean` is adapted from Samuel Schlesinger's CslibFrontier at commit `57deffba5aa1438aa6968467c097315681bf5033`. The Apache-2.0 license and provenance are retained in `LICENSE-cslib-frontier` and the source header. That license applies to the credited adaptation; no broader license is granted here for the remaining owner-authored material.
