# PAP-687 — Frozen Prime Arithmetic Property

Status: frozen interface, not a proved arithmetic estimate.
Branch: main
Lean carrier: `Erdos687Jacobs.Spine.PAP687`
Lean source: `Erdos687Jacobs/Spine/D90Attempt.lean`

## 1. Frozen arithmetic statement

For each cutoff x≥2 and arbitrary assignment a(p) of one forbidden
residue class modulo every prime p≤x:

1. choose an initial interval [1,B(x)];
2. choose a small-prime cutoff z(x)≤x;
3. form the exact small-prime sifted set
   [
   S_{x,a}={1≤n≤B(x): n\not\equiv a(p)\pmod p
       \text{ for every prime }p≤z(x)};
   ]
4. let the remaining primes be z(x)<p≤x.

PAP-687 is the uniform strict occupancy inequality
[
\sum_{z(x)<p≤x}
  \#\{n∈S_{x,a}:n\equiv a(p)\pmod p\}
  < |S_{x,a}|.
]
It must hold for every x≥2 and every assignment a. The initial bound
B has the selected parent growth
[
B(x)=O\!\left(x(\log x)^2(\log\log x)^C\right)
]
for some C≥0, and z(x)≤x.

This is the frozen sufficient prime-arithmetic interface. It is
stronger and more directly usable than a bare variance statement:
the D137-D139 variance formulation is a candidate analytic route for
proving this occupancy inequality, but no variance-to-budget
implication is silently assumed.

## 2. Why it implies a survivor

The union of all remaining-prime hit sets has cardinality at most
the sum of their cardinalities. PAP-687 says this sum is strictly
smaller than |S|. Hence some n∈S is missed by every remaining prime.
By the definition of S, it is also missed by every small prime.
Therefore
[
\forall x≥2,\forall a,\exists 1≤n≤B(x),\quad
n\not\equiv a(p)\pmod p\quad(\forall p≤x).
]
This is D12, the uniform survivor certificate.

## 3. Leaned downstream chain

The current Lean source formalizes:
[
\texttt{PAP687}
\Longrightarrow \texttt{D12Input}
\Longrightarrow \texttt{ERDOS687\_R1\_H1}
\Longrightarrow \texttt{ERDOS687\_MAIER\_POMERANCE}.
]

- `d90_unionBound_exists_avoiding_large_primes`: finite union-bound theorem.
- `d12Input_of_unionBoundBudget`: constructs the exact D12 input.
- `conditional_parent_of_D12`: obtains the selected parent growth bound.
- `conditional_maier_pomerance_of_D12`: applies the existing parent-to-target theorem.
- `conditional_maier_pomerance_of_PAP687`: the frozen PAP receiver.
- `ERDOS687_PAP687_CONDITIONAL_CLOSURE`: package-root theorem.

The former admitted `d90_unionBound_budget` theorem has been removed.
PAP-687 is an explicit hypothesis, not an axiom or a proved theorem.

## 4. Evidence boundary

This freeze fixes the target and its formal interface. It does NOT prove
PAP-687. The unresolved research obligation is now exactly the proof
that the prime-residue occupancy inequality holds with a B(x) satisfying
the stated growth condition. The D95/D100 variance and large-sieve
program remains a candidate route to that inequality.

Native compilation of the package root is required before calling the
downstream Lean chain build-verified. A successful build is not final
theorem certification or proof of PAP-687.


## 5. Named B-Tier alias

The frozen strict occupancy endpoint is also indexed as FROZEN_ERDOS_MIN, with no change to its mathematical statement.

B-Tier attachment: Erdos687Jacobs/FROZEN_ERDOS_MIN_B-TIER.txt
Parent register: Erdos687Jacobs/PAP-687_B-TIER.txt

The alias file indexes the exact CRT, Fourier, occupancy, incidence, variance, and recurrence identities from the project, and records the known scope corrections. FROZEN_ERDOS_MIN and PAP-687 are one and the same active primitive WX obligation. This naming/indexing operation does not prove the occupancy inequality or promote any endpoint to BX.
