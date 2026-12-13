# The Gilbert–Pollak inequality for finite planar networks

For any finite set of points in the Euclidean plane, let $M$ be the length of a minimum spanning tree on those points. Every finite network connecting the points, even one that can introduce arbitrary additional vertices, has length at least

$$
\frac{\sqrt{3}}{2} M.
$$

[Read the statement](Challenge.lean) · [See the proof entry point](Solution.lean) · [Follow the mathematical argument](PROOF.md) · [Check the metadata](formalization.yaml)

## What is proved

The declaration compared by [Comparator](comparator.json) is `GilbertPollakAudit.gilbert_pollak`. Its statement uses only Mathlib and locally defined terms. The existential quantifier chooses a tree **before** the universal quantifier ranges over competing networks. The theorem includes minimality among all trees using only terminals.

Points are pairs of real numbers. An edge contributes the square root of the sum of the squared coordinate differences. A walk can follow edges in either direction. Deleting any edge of the tree disconnects its ends, so the tree has no loops, reversed duplicates or cycles. The competing network can contain all of these. Its endpoints need not be terminals and there is no bound on their number beyond finiteness. Crossing segments can always be split at a crossing if a junction there is intended.

Every Euclidean Steiner tree is one of these competitors. Conversely, from any competitor connecting a nonempty terminal set, discard other components and delete cycle edges to get a tree of no greater length. Thus taking the infimum over competitors gives the usual Steiner minimum length. Cross multiplication avoids division by zero for empty sets and singletons, where the empty tree suffices. The formalized claim is the lower bound. It makes no assertion about equality cases.

## How to check it

Use [elan](https://github.com/leanprover/elan) with the committed Lean 4.35.0 toolchain and [dependency lockfile](lake-manifest.json). From the repository root, run

```sh
lake exe cache get
lake build
```

For a proof-only build, use `lake build Solution`. The two roots are separate. Challenge contains a single intentional `sorry` for the statement under comparison. Solution has the same statement and imports the proof alone. To see the axioms, run the following in a separate Lean file with `lake env lean`.

```lean
import Solution
#print axioms GilbertPollakAudit.gilbert_pollak
```

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [GitHub workflow](.github/workflows/palomar.yml) runs Palomar's full mechanical preflight on pushes to this branch. Its report covers the exact commit tested. It does not register a result or request an editorial review.

## Where the proof lives

The proof identifies the plane with the complex numbers. [Reduction](GPProof/Reduction.lean) defines the costs, reduces the problem to balanced trees, and contains the abstract rounding and connectivity lemmas. [Reciprocal](GPProof/Reciprocal.lean) and [Lines](GPProof/Lines.lean) develop the two coordinate systems. [Envelope](GPProof/Envelope.lean), [Chords](GPProof/Chords.lean) and [Walls](GPProof/Walls.lean) produce a subdivision and distinguish different lifts of repeated coordinates. [Contours](GPProof/Contours.lean), [Sheets](GPProof/Sheets.lean), [Comparison](GPProof/Comparison.lean), [Trace](GPProof/Trace.lean) and [Sectors](GPProof/Sectors.lean) implement the geometric construction and the comparison. The [construction guide](ASSEMBLY.md) explains the finite gluing argument.

The final [inequality module](GPProof/Inequality.lean) supplies the geometric input, proves the infimum inequality `GilbertPollak.Plane.gilbert_pollak`, and transfers the path and length statements to Cartesian coordinates. The last step in Solution uses `GilbertPollakAudit.verified` by definitional equality. No sampled configurations or numerical estimates are used as premises.

## Sources and provenance

The problem comes from [Gilbert and Pollak (1968)](https://doi.org/10.1137/0116001). [Du and Hwang (1990)](https://pmc.ncbi.nlm.nih.gov/articles/PMC55186/) state the inequality explicitly in their announcement. [Ivanov and Tuzhilin (2014)](https://arxiv.org/abs/1402.6079) discuss a gap in the characteristic-area argument. The present proof does not invoke that argument. [De Wet (2008)](https://doi.org/10.5784/24-2-66) inspired the rounding step for triangular-lattice labels. The terminal points remain arbitrary. See also [Ke and colleagues (2026)](https://proceedings.mlr.press/v306/ke26a.html) for a recent treatment of lower bounds. No claim of priority or novelty is made.

This branch reorganizes the [earlier Lean 4.34.1 development](https://github.com/ji-zeng/gilbert-pollak-lean/tree/9066970ee75515b3e9d2c644b4df87c812b3e2f3) into twelve modules plus the two Comparator roots. The [Left to Solve submission](https://github.com/lefttosolve2/open-math-agents/pull/287897) presents the same argument with a different graph interface.

Ji Zeng directed the project and is responsible for this formalization. OpenAI Codex generated the mathematical argument and Lean proofs, prepared the documentation and ported the project. Separate Codex agents checked parts of the argument. No independent human review is claimed. See [formalization.yaml](formalization.yaml) for scope and production details.

Released under the [Apache License 2.0](LICENSE).
