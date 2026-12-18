# Lean proofs for angular cycles

## Proof map

Start with [the viewing condition and main theorem](AngleTotals.lean#L104). The hypothesis `hs` requires disjoint opposite edges only for four vertices. For the full list of checked statements and their axioms, see [Audit.lean](Audit.lean) and its [recorded output](Recheck.txt).

```mermaid
flowchart TD
    A[Four vertices] --> D[Uniform bounds]
    B[Five vertices] --> D
    C[Six or more vertices] --> D
    E[Five-point packing] --> B
    D --> F[Exact infima]
    G[Quadrilateral construction] --> F
```

| Proof step | Where to read |
| --- | --- |
| Four vertices | [Sweep.four](AngleTotals.lean#L79) applies the quadrilateral bound. |
| Five vertices | [fiveMoment](AnalyticFive.lean#L11) supplies the packing estimate for [analyticFive](AnalyticFive.lean#L30). [pentagon_explicit](ScaledFive.lean#L41) gives the stronger bounds at arbitrary scale. |
| Six or more vertices | [sixUp](Many.lean#L251) handles the large cycles. |
| Sharpness | [sharp](SharpAngle.lean#L157) constructs quadrilaterals. [simultaneous](Optimal.lean#L39) and [optimal](Optimal.lean#L50) establish the two infima over the [eligible cycles](Optimal.lean#L9). |

Use the [reproduction commands](#reproduction) to check the proofs. The project uses `bash build.sh` to compile the modules and run the axiom audit.

## Five-vertex bounds

The main entry point is `Sweep.pentagon_explicit` in `ScaledFive.lean`. The two shorter statements are `Direct.analyticFive` and `Direct.fiveMoment` in `AnalyticFive.lean`. The latter proves the packing theorem from separation alone.

Take five points in the Euclidean plane in any cyclic order, with distances between distinct points at least δ > 0. Suppose one point O sees every edge under a smaller angle strictly greater than θ, with π/2 ≤ θ < π. If the edge lengths are ℓᵢ, then

    ∑ ℓᵢ² > (178/25 − 4 cos θ) δ²
    ∑ ℓᵢ  > (3 + 4 sin(θ/2)) δ.

No simplicity condition is imposed for five vertices. The normalized proof uses φ = π − θ, s = cos φ and K(s) = √((1+s)/2). Thus K(s) = sin(θ/2). No optimality claim is made for fixed size five.

## Reproduction

Use Lean 4.33.1 and mathlib v4.33.1 with the supplied toolchain and Lake configuration. In the extracted directory run

    lake update
    lake exe cache get
    bash build.sh

The shell script compiles the modules with Lean, with three independent branches running in parallel. It writes the output of Audit.lean to Recheck.txt. The distribution contains source files, a reference audit and build log. A fresh copy will need to obtain mathlib and its dependencies. The local verification used an existing mathlib cache and the same script's inner build stage. The clean build started with no compiled project modules.

The checks in Audit.lean include the actual statements and axiom lists. The fourteen audited declarations should report exactly propext, Classical.choice and Quot.sound. All decimals in the inequalities are exact rational numbers. The proof uses ordinary kernel-checked tactics, including finite logical case splits. It requires no numerical subdivision certificates or native_decide.

## Reading the argument

1. **Packing.** Read Packing.md for the geometry. FourPack proves the smaller subset bounds. Optimum, Frame and Degree reduce a hypothetical minimizer to a graph of minimum degree two. Basis, Contact, Diagonal, Cycle and Contacts exclude the three possible subgraphs. The finite propositional implication in Direct.contactLogic is checked by grind. Direct.fiveMoment and Direct.packing assemble the results.
2. **Angles.** In angular.lean, Direct.wrap converts arguments to signed turns about the antipodal direction. Direct.ends and Direct.gap show that the sum of the distances from the turn endpoints is at least 3φ − π for π/3 ≤ φ ≤ π/2. Direct.slideSum converts this to the cosine inequality in Direct.oddCost. Direct.watts is the cosine law.
3. **Radii.** In Radii.lean, the truncated sums at 0.5, 1 and 1.4 give the finite estimate used in Section 4. A piecewise linear lower bound for the square root gives ∑ rᵢ > 3.59. Direct.Base.prod bounds adjacent products. Direct.Base.path proves the sufficient lower bound 1.3 for the four remaining products after any deletion.
4. **Energy.** Ordinary.lean treats minimum radius at least 1/5. Cancel.lean and Tiny.lean handle a closer vertex by bounding the projections of two almost opposite pairs. Direct.energy chooses a slightly tighter threshold, possible because all five angle inequalities are strict. This handles the endpoint θ = π/2 without requiring a separate strict concavity theorem.
5. **Perimeter.** Direct.deleted bounds the energy after any deletion. Direct.lengths in Perimeter.lean deletes a longest edge. When its length is at most 2K, every edge satisfies the same cap. Otherwise the proof bounds the excess on the other four using their sum. Both cases contradict a perimeter at most 3 + 4K.
6. **Assembly.** Direct.pentagon in Direct.lean explicitly takes the packing input. Direct.analyticFive discharges it, and Sweep.five supplies the uniform result expected by AngleTotals. ScaledFive translates and rescales the stronger bounds.

## General theorem

For a plane polygon let δ > 0 be a lower bound for the distance between any two different vertices, including nonadjacent pairs. A single point O sees every edge under a smaller angle strictly greater than θ, with π/2 ≤ θ < π. Let P be the sum of edge lengths and E the sum of their squares. Put

    s = cos(π − θ)
    K = √((1 + s)/2)
    Q = max(1, 4s² − 2)
    CP = Q − 3 + 2K + √(1 + Q² + 2Qs)
    CE = 2Q² + 2s(1 + Q).

For every simple polygon of size n ≥ 4, P > (n + CP)δ and E > (n + CE)δ². The proof only needs nonadjacent sides to be disjoint when n = 4. For n ≥ 5 the proof works even with crossings. O cannot coincide with a vertex because Lean defines the angle with a zero vector as π/2.

The constants are uniform over n ≥ 4. Both are greatest lower bounds of the corresponding excesses with minimum separation one. The infima are approached simultaneously by simple quadrilaterals and never attained. This makes no claim of separate optimality at each fixed n > 4.

| Lean declaration | Meaning |
| --- | --- |
| Sweep.angle_totals | Both strict bounds at arbitrary scale and viewing point |
| Sweep.triangle | For n ≥ 3, either budget implies n = 3 and θ < 2π/3 |
| Sweep.sharp | Explicit simultaneous approximations for every ε > 0 |
| Sweep.simultaneous | Both excesses lie in open intervals of width ε above the bounds |
| Sweep.optimal | Both IsGLB statements for the original simple polygon class |
| Sweep.triangle_attains | An equilateral triangle meets both budgets below 120° in the specified range |
| Sweep.square_attains | A square has zero excess below 90° |
| Sweep.impossible | A nonempty cycle cannot satisfy the strict condition at or above 180° |


For n ≥ 6 the general theorem retains the earlier Lean proof via PolygonSizes, Radial and Many. The quadrilateral modules and sharpness constructions also come from the earlier project. The revised manuscript describes the direct five-vertex proof and the shortest-diagonal packing argument.

PolygonSizes.lean includes adapted material credited in its header. The original LICENSE and NOTICE are included. This project was developed with AI assistance.
