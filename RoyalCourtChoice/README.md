# Royal Court and the Axiom of Choice

PreLean r1 · 27 December 2026 · Prepared source, native check pending

The main declaration is `RoyalCourtChoice.ROYAL_COURT_IFF_AC` in
`RoyalCourtChoice/main.lean`. It compares a continuous coloring statement
with the existence of total single-valued choice graphs for arbitrary
families of nonempty types. Index and fiber universes may differ.

## What the real statement says

Write $w_n=\zeta(2n+5)/(2^{3^{n+2}}+1)$ for $n\ge 0$. The source defines
each odd zeta value by its positive real Dirichlet series. With
$a=\zeta(3)+\sum_n w_n$ and $b=a+\sum_n w_n$, the set is
$K=\{a+\sum_n x_nw_n:x_n\in\{0,1\}\}$. This shifts the original digit
index by one. The declarations `lo_min` and `hi_max` identify its extrema.

For every family $(I_l)_{l\in L}$ of nonempty sets, require a **single**
continuous map from the topological disjoint union of the powers $K^{I_l}$
to the discrete space of two colors. For three inputs in a common component,
if $x_i+y_i+z_i\in a+b+K$ at every coordinate, their colors cannot all agree.
Repeated inputs are allowed. There are no tests across components.

## Main proof

1. **Forward from a choice graph.** Total weight $S=b-a$ is positive.
   The tail $T$ after the first digit satisfies $T\le S/10$ by termwise
   comparison. All points lie in $[a,a+T]$ or $[b-T,b]$. Since $3T<S$,
   monochromatic triples under the midpoint coloring miss $a+b+K$.
   Reading this continuous bit on the graph's unique coordinate in each
   component yields the required common coloring.
2. **Reverse from a coloring.** Use only the vertices with entries $a,b$.
   A triple containing both values at every position automatically passes
   the sum test. Name the color of the full vertex the top color. Continuity
   there yields a finite support with that color. Split the support into a
   singleton and the remaining list. Testing those two sets with the complement
   of their union proves one of them has the top color. Induction gives a
   winning singleton. Two winning singletons must agree. On the binary cube,
   `Cube.readout` proves that a set has the top color exactly when it contains
   that index.
3. **Simultaneous selection.** The formula for the graph is that the singleton
   has the top color. The finite support only appears inside each component's
   existence proof. No family of finite supports is selected.

## Theorem map

| Declaration | Scope |
| --- | --- |
| `Cube.recover` | Unique winning coordinate from admissibility and locality at the full vertex |
| `CUBE_IFF_GRAPH_AC` | Continuous binary cube colorings and choice graphs, with explicit excluded middle |
| `DIGIT_COURT_IFF_AC` | All digit arrays on $I_l\times\mathbb N$, with explicit excluded middle |
| `ROYAL_COURT_FAMILY_IFF` | The real coloring and selection graph for the same family, even if a fiber is empty |
| `ROYAL_COURT_IFF_AC` | Universal real statement and graph form of Choice |
| `REAL_IFF_DIGITS` | Existence in either formulation for the same family, via the choice graph |
| `ROYAL_COURT_IFF_FUNCTION_AC` | Optional data-valued formulation with an explicit unique-graph realization parameter |

## Foundations and evidence

The proof in the research note is over ZF. These files encode its mathematics
in Lean's type theory. They do not formalize provability in a first-order ZF
deduction system. In ZF a function is a total single-valued graph.
`GraphAC` uses that convention. In Lean, turning a uniquely specified graph
into data is a separate operation. Only the optional `FunctionAC` equivalence
takes `UniqueAssembly` as a hypothesis.

The modules `Spine.Core` and `Spine.Codes` import only Init and each other
in dependency order. Their classical reasoning takes `LogicEM` as a parameter.
The real and topological layers use standard Mathlib and classical logic,
including `Classical.em` and proposition decidability. Expect foundational
Choice dependencies in the real layer. Its success alone would not demonstrate
a choice-free kernel derivation. The separate `RoyalCourtChoice.Review`
module is prepared for native reporting on both layers.

The file `RoyalCourtChoice.lean` imports the main theorem. The project pins
Lean 4.33.0 and the Mathlib revision and transitive lock from the FRONTIER10C
package at attack-on-stokes revision b3412a5cd1bad317b9f03e57c858a13f7afb22b3.
No new worker request, compilation, axiom report, certification or publication
is represented by this package. The single-set dense-coloring statement about
free ultrafilters is a different endpoint and is outside this package.
