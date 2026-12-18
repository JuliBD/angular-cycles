# Sharp uniform length and energy bounds for separated cycles with intersecting angular lenses

[Manuscript (17 pages)](AngularCycles-Revised.pdf) · [Main theorem in Lean](lean/AngleTotals.lean#L107) · [Axiom audit](lean/Recheck.txt) · [Five-vertex proof (7 pages)](PentagonProof-Revised.pdf)

[![Lean proofs](https://github.com/JuliBD/angular-cycles/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/JuliBD/angular-cycles/actions/workflows/lean.yml)

**AI-assisted research draft seeking expert feedback.** How short can a cycle be if the open disks with its edges as diameters share a point?

## The right-angle case

Take a simple polygon with $n \ge 4$ vertices in the plane. Suppose **every pair** of vertices is at least one unit apart, including pairs that are not neighbors. If a single point lies strictly inside every edge's diameter disk, the edge lengths satisfy

$$
\sum_i \ell_i > n+2\sqrt{2}-2, \qquad \sum_i \ell_i^2 > n+2.
$$

**What does uniform sharpness mean?** Neither additive constant can be increased if the inequalities must hold for every $n \ge 4$. One family of concave quadrilaterals approaches both bounds simultaneously. For $n \ge 5$, the inequalities hold even when edges cross.

Why insist on open disks? A unit square's center lies on the boundary of all four disks. Its perimeter and sum of squared edge lengths are both four. Allowing that boundary point would invalidate both inequalities.

## The general question

Replace the disk condition by requiring a point $O$ from which each edge subtends an angle strictly greater than $\theta$, with $\pi/2 \le \theta \lt \pi$. Theorem 1 on page 1 gives the two sharp bounds. The extremal family changes at 150°, when keeping one diagonal at least one unit long forces unequal side lengths. Section 2 gives the construction.

The related papers by [Soberón and Tang](https://arxiv.org/abs/2011.12218) and [Pirahmad, Polyanskii and Vasilevskii](https://arxiv.org/abs/2108.09795) study existence of suitable orders. This draft asks for lower bounds on the cost of every qualifying order under a separation condition.

## Open questions

* **Fixed size.** At 90°, the [five-vertex proof](PentagonProof-Revised.pdf) gives a squared-length sum greater than 7.12, compared with 7 from the uniform bound. For each fixed $n \ge 5$ and feasible angle threshold, what are the exact infima? Can one sequence approach both?
* **Crossing quadrilaterals.** At 90°, the crossing example in the manuscript approaches the same two bounds as the simple quadrilaterals. Do the inequalities still hold if we allow crossings at four vertices throughout the angular range?

## Feedback sought

* Is this extremal question already answered, or does it follow readily from known results?
* Does Theorem 1 accurately express the intended geometric conditions, particularly strictness, separation and the restriction at four vertices?
* Is there a gap in the exposition, a difference between the manuscript and Lean, or an important missing reference?

A reference or a single observation is welcome. The project makes no claim of priority. The draft has not been independently peer reviewed.

## Project history and AI use

I submitted [the original square proof to Left to Solve](https://github.com/lefttosolve2/open-math-agents/pull/229618) with assistance from Gemini 4 Neon. I then explored generalizations with ChatGPT, including replacing individual edge constraints with a total length bound and varying the viewing angle. ChatGPT contributed substantially to the later mathematical arguments, Lean formalization and manuscript. I have not independently checked every step of the later proofs.

## How to check the formalization

Start with the [Lean proof map](lean/README.md#proof-map) or the appendix on page 17. The code uses Lean 4.33.1 and mathlib v4.33.1.

| Question | Entry point |
| --- | --- |
| What is the precise angle condition and conclusion? | [Viewed and angle_totals](lean/AngleTotals.lean#L104) |
| What is the class over which sharpness is proved? | [Eligible and excesses](lean/Optimal.lean#L9), [optimal](lean/Optimal.lean#L50) |
| Is the five-point packing bound a hypothesis? | [fiveMoment and analyticFive](lean/AnalyticFive.lean#L11) prove and use it |
| What does the stronger pentagon result say? | [pentagon_explicit](lean/ScaledFive.lean#L41) |

With Git, Bash and Lean's elan toolchain manager installed, start at the repository root and run

```bash
cd lean
lake update
lake exe cache get
bash build.sh
```

The [build guide](lean/README.md) explains the dependencies. The [archived build log](lean/Build.log) and [audit](lean/Recheck.txt) record a previous run. The audit checks the axioms used by the formal statements. It cannot establish novelty, significance, or correspondence between the mathematical prose and those statements.

Both PDF sources are self-contained. Run pdfLaTeX twice on [the paper](AngularCycles-Revised.tex) or [the note](PentagonProof-Revised.tex). Upstream attribution is preserved in [PolygonSizes.lean](lean/PolygonSizes.lean#L19), [LICENSE](lean/LICENSE) and [NOTICE](lean/NOTICE).
