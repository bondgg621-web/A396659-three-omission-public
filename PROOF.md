# A396659: three omitted arcs (verification package; no priority claim)

This is AI-assisted research material prepared for independent verification. A formal Lean proof does not by itself establish human review, originality, authorship, OEIS acceptance, or journal acceptance.

Let V=[n], n>=3, s=0. T(n,k) counts ordered contiguous edge walks on the complete directed graph with all n^2 arcs including loops, with fixed start s, first k-1 arcs distinct, last arc a repeat, and every vertex visited. We show

T(n,n^2-2)/(n!)^n = (4n^3-17n^2+25n-13)/(n^2(n-1)).

## 1. Partition by missing arcs and last-exit trees

The distinct prefix has n^2-3 arcs. Let A be the three missing arcs, H the complementary directed graph, t the prefix endpoint, a_v the outdegree in A. The required balance in A is either zero everywhere (t=s), or -1 at s and +1 at t. Conversely the count can be obtained by Euler trails in H. Every vertex must be visited by any such trail: otherwise all 2n-1 arcs incident to that vertex would be in A, impossible for n>=3. Also a_v<=2: if all three missing arcs had the same tail v, at most one could be a loop, and its outdegree minus indegree in A would be at least 2, violating balance. Thus all retained outdegrees d_v=n-a_v are positive, even at n=3.

A directed in-arborescence to t is a collection containing exactly one outward arc from each vertex other than t, with all such arcs leading eventually to t. Let tau_t(H) count these. An Euler trail from s to t fixes one such tree by selecting the last outgoing arc at every non-root vertex. Those last exit times strictly increase along a selected arc whose head is not t, so no directed cycle can arise. At each non-root vertex, order the remaining d_v-1 arcs arbitrarily, and at t order all d_t arcs arbitrarily. In the reverse construction, start at s and always follow the first unused outgoing arc of the ordered list. Stop only when no arc remains available. Degree balance forces this first stop to be at t. If any arc remains unused, the residual graph is balanced, and its vertex with unused outgoing arcs has its reserved last-exit arc unused. Its head in turn has an unused outgoing arc by residual balance. Following reserved arcs reaches t, contradicting absence of unused outgoing arcs there. Thus every arc is used, and the construction is inverse to extracting the ordered lists and tree. This applies to open and closed walks and permits loops in arbitrary positions.

The final repeated arc can be any of d_t previously used outgoing arcs. Hence contribution = tau_t(H) * d_t! * product_(v!=t)(d_v-1)! * d_t. For the complete graph, tau_t=n^(n-2), by the directed matrix-tree theorem since the reduced Laplacian is nI-J (size n-1). Thus the full ratio denominator T(n,n^2+1)=(n!)^n. The normalized contribution of A is therefore

  (tau_t(H)/n^(n-2)) * ((n-a_t)/n) /
  [product_(j=0..a_t-1)(n-j) * product_(v!=t) product_(j=1..a_v)(n-j)].

## 2. Complete structural classification, not numerical extrapolation

Every balanced finite digraph decomposes into simple directed cycles: start with an edge, follow unused outgoing edges until a cycle is found, remove that cycle, and iterate with residual balances unchanged. If A is unbalanced, add a distinguished artificial s->t arc (even if this produces parallel arcs) to make balances zero. A cycle containing the new arc is simple, so deleting it yields a simple t->s path; the residual original edges are balanced. Since A has exactly three distinct arcs, the only possible types are:

Closed: 3 loops; a 2-cycle and a loop; a 3-cycle. For 3 loops root s is present or absent (2 types). For 2-cycle and loop, if s is on the cycle, the loop is on s, the other vertex, or outside. If s is outside the cycle, the loop is on s, a cycle member, or elsewhere (6 types). For a 3-cycle, root present or absent (2 types). Thus 10 types.

Open: simple 3-path (1 type); simple 2-path and a loop (on one of its three ordered vertices or outside, 4 types); simple 1-path and two different loops (both endpoints, one of two endpoints and outside, or both outside, 4 types); simple 1-path and a 2-cycle (sharing s, sharing t, or disjoint, 3 types). The cycle cannot share both endpoints because it would reuse t->s. Thus 12 types. These are disjoint, since the non-loop edge structure and the imbalance determine the path and cycle: in the only possible path+non-loop-cycle case the 2-cycle is unique. Other cases are distinguished by number of loops and the length of the residual path or cycle. Each type involves <=3 non-start vertices, so the 22-row table suffices for all n. On fixed r non-start labels, the number of labelings m is r! divided by the automorphism count fixing s, read directly from the representative graph. Total embeddings are m*binom(n-1,r). For n=3 types needing r=3 are absent and their factor vanishes. There are no poles at n=3 because a_v<=2.

## 3. Tree count ratios

Delete the row/column t of the out-Laplacian; the complete graph minor is K=nI-J, inverse (I+J)/n. Loops do not change the Laplacian. For each missing nonloop arc u->v with u!=t, reduce the minor by e_u(e_u-e_v)^T (e_t=0). By the matrix determinant lemma, the tree ratio is det(I+C/n) where C_ij= -(delta(u_i,u_j)+1 - (delta(v_i,u_j)+1 if v_i!=t, else 0)). This applies to any retained graph; zero determinant means no arborescence and hence no contribution. For missing arcs forming a 2-cycle, the ratio is (n-2)/n whether or not t sits on that cycle (either a single root-directed update or a rank-one two-cycle matrix). For a 3-cycle the ratio is (n^2-3n+3)/n^2 whether root lies on it (2x2 determinant) or not (3x3 cycle Laplacian). For an open path of length ell from t to s in the missing graph, the first arc, with tail t, is ignored; the remaining ell-1 updates form a triangular matrix with diagonal -1, giving ((n-1)/n)^(ell-1). When the path consists of one arc plus a cycle, that arc has tail t and makes no contribution to the minor. Thus each type uses one of just five ratios (1, (n-2)/n, (n^2-3n+3)/n^2, (n-1)/n, ((n-1)/n)^2). The closed/open sums from analytic-audit.log (individual rows retained) are

  C=(n^4-n^3-5n^2+10n-6)/n^4,
  O=(3n^5-15n^4+29n^3-28n^2+16n-6)/(n^4(n-1)).

Their sum simplifies to the stated result. The proof therefore covers n=3 directly, not just by separate enumeration. At n=2 the target length 2 is outside the OEIS domain and cannot cover both vertices with a repeated directed arc; no extension is claimed.

## Checks/status

The table in analytic_audit.py is manually classified, then SymPy compares each tree ratio to the determinant of the rank <=3 update and verifies the exact symbolic sum. Independent enumeration and trail checks are recorded in the included verification logs. The full all-n result now has a Lean 4.19.0 proof, `A396659Counting.A396659_target` in `MainTheorem.lean`, from the literal finite enumeration in `Target.lean`. The Lean route uses a second, more direct finite partition by the number r of distinct non-start labels: exactly 0, 3, 22 and 24 admissible labeled patterns for r=0,1,2,3, respectively. Both transport to chosen labels and their multiplicity are proved, and the exact finite sum is evaluated symbolically in `RankEvaluation.lean`. The compiler axiom audit reports only standard propext, Classical.choice and Quot.sound. Formal verification does not prove novelty or replace human review of the correspondence to the OEIS definition. Do not submit or claim priority without the owner’s review and approval.

Additional independent_small.py checks: direct enumeration of arborescence parent choices (not determinants) and every admissible missing set for n=3,4,5 gave 28,99,240 sets and exact counts 204,490752,46531584000 respectively, and matched every manually listed orbit multiplicity. This does not replace all-n proof.

## Formal rank totals
For n >= 3 the total normalized contributions at a fixed r-element set of non-start labels are:

- r=0: 0;
- r=1: (3n-5)/(n^3(n-1));
- r=2: 2(11n^4-47n^3+69n^2-40n+6)/(n^4(n-2)(n-1)^2);
- r=3: 6(2n-1)^2/(n^4(n-1)).

Multiply each by binom(n-1,r), add, and simplify. The actual enumeration, transport, determinant and factorial weights are all verified in Lean; no numerical extrapolation is used.
