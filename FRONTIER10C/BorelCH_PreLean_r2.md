# Royal Court Borel Isometry Theorem

## PreLean r2

The entry point is `FRONTIER10C.BorelCH.main : FRONTIER10C.BorelCH.T03_Equivalence`.
The original definitions in `Spine/Statements.lean` are unchanged. The proof uses
no extra hypothesis. This is a source candidate. No compiler, kernel or CI result
is attached.

| Frozen proposition | Proof declaration in `FRONTIER10C.BorelCH` |
|---|---|
| `T01_Forward` | `forward_isometry` |
| `T02_Reverse` | `reverse_isometry` |
| `T03_Equivalence` | `main` |
| `CH ↔ BorelIsometry` | `ch_iff_borelIsometry` |

## Sharp bound for one fixed alphabet

Fix any discrete alphabet I of size ℵ₂ and write W = I^ℕ. For an arbitrary
index type J the following statements are equivalent.

1. Every J-indexed Borel cover of W has a member containing an isometric copy of W.
2. Every coloring W → J with Borel fibers admits a monochromatic isometric copy of W.
3. The cardinality of J is at most ℵ₁.

The first two assertions use the prefix metric from the frozen endpoint.
The covers may overlap. There is no topology on J and no regularity requirement
on arbitrary unions of fibers.

| Intermediate theorem | Role |
|---|---|
| `cover_of_small` | Gives 3 → 1 by constructing a copy in one cover member |
| `colors_of_cover` | Gives 1 → 2 by taking the fibers as the cover |
| `colors_lt` | Gives the strict bound on the number of colors for any nontrivial alphabet |
| `colorPrinciple_iff` | Gives 2 ↔ 3 |
| `coverPrinciple_iff` | Gives 1 ↔ 3 |
| `ch_iff_fixed` | Specializes 2 ↔ 3 to real colors on a single alphabet |

For real colors, the continuum is at least ℵ₁, so the upper bound in 3 is
equivalent to CH. T01 applies this argument to each alphabet in the frozen
statement. T02 uses the discrete type underlying ℵ₂ as a single test case.

## Project layout

This archive follows the repository root layout of the existing
`FRONTIER10C` package in `randogelist/attack-on-stokes`. It adds the
`FRONTIER10C/FRONTIER10C/BorelCH/` module tree. The standalone file
`BorelCH_PreLean_r2.lean` contains the same declarations in dependency order.
Choose one version per import graph to avoid duplicate declarations.

| Setting | Value |
|---|---|
| Module target | `+FRONTIER10C.BorelCH.main:leanArts` |
| Lean toolchain | `leanprover/lean4:v4.33.0` |
| Project Mathlib revision | `db584cd6d46c92f209a44c0f1c829460d327499d` |
| External imports | `Mathlib` |

## Argument

Let I be a discrete alphabet of size ℵ₂. Words are infinite sequences of letters.
For distinct words, distance is 2 raised to the negative index of the first
difference. An isometry into the word space may have proper image.

1. **Bounds and Avoidance.** A rule at position k forbids at most ℵ₁ letters
   using only the preceding k letters. A set is captured from n if one rule
   catches every word at some position k ≥ n. Pointwise union combines at most
   ℵ₁ rules into one. Choosing one allowed digit at each stage produces a word
   escaping any given rule. Thus any cover by at most ℵ₁ sets has a member
   escaping capture.
2. **The splitting step.** If A escapes capture from n, then ℵ₂ letters a yield
   slices of A with nth letter a which escape capture from n + 1. Otherwise one
   could forbid the at most ℵ₁ surviving letters at n, then use the rule for
   each remaining slice after reading that digit. Restricting to one of countably
   many witness digits also preserves escape for at least one choice.
3. **Witness.** The selected Borel member is the projection of a closed set F in
   the product with Baire space. Simultaneous induction gives codes for a set
   and its complement. Open sets are countable unions of closed sets in the
   metrizable word space. A tag digit codes a countable union, and pairing
   interleaves the witnesses of a countable intersection. The alphabet can be
   uncountable. Only individual fibers are assumed Borel.
4. **Fusion and Prefix.** Choose a witness for each word in the selected set. At each
   node assign distinct surviving letters to the input letters, then select
   a surviving witness digit for each child. Along a branch, both coordinates
   stabilize at digit k after step k + 1. Their joint limit lies in F by
   closedness. Its witness gives membership directly. Common prefixes give identical states and differing next
   letters give differing output letters. This preserves the first difference
   exactly and gives the isometry for `PiNat.metricSpace`.
5. **Reverse.** If there are at least ℵ₂ colors, inject the alphabet
   into J and color by the image of the first letter. Each fiber is
   open. Words starting with distinct letters cannot both map into one fiber
   under an isometry, since the length-one cylinder is determined by distance.

The equivalence is the target. Neither direction asserts a decision of CH.
