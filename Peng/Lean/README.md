# Peng’s Problem 3.4 in Lean 4

The problem is [Sai Peng, equation (3.13)](https://arxiv.org/pdf/2606.27606#page=7). The definitions of A, E3 and C in [PengCore.lean](PengCore.lean) are the finite sums in the Left to Solve formulation, in namespace `OMA.S_arxiv_2606_27606`. The hypothesis `cut` says the sequence vanishes above N. All indices used in the sums start at 1.

## What Lean proves

The exact factor **2** is proved for a class of sequences with arbitrarily large finite support. There are no pending numerical checks in this result. A [standalone Lean source](standalone/PengCritical.lean) and [its log](standalone/PengCritical.log) contain the entire argument, independent of the Fourier and support certificates.

For $U_i=i^{5/3}x_i$ define
$$
 P=\sum_{i=1}^{N}(U_i-U_{i+1})_+,\qquad
 M=\sum_{i=1}^{N}(U_{i+1}-U_i)_+ .
$$
Here $U_{N+1}=0$. The first entry is not counted as an increase. [Variation.lean](Variation.lean) proves
$$
 2AE_3-C\ge\frac{3}{20}P^3-18(3P^2M+M^3).
$$

The main declarations below are in `Peng.Critical`.

| Lean declaration | Conclusion |
|---|---|
| `variation_bound` | Quantitative inequality above for any finite real sequence |
| `critical_variation` | Factor 2 if $400M\le P$ |
| `critical_variation_strict` | Strict inequality under that condition if some positive-index entry is positive |
| `critical_monotone_remainder` | Deficit at least $3x_1^3/20$ if $U$ is nonincreasing |
| `power_law` | Deficit at least $3/20$ on every nonempty truncation of $x_i=i^{-5/3}$ |
| `dilate_variation`, `dilate_monotone` | Corresponding exact bounds after compressing a sequence supported on multiples of a positive integer |

The proof decomposes the sequence as a signed sum of truncated power laws. [Shell.lean](Shell.lean) and [ShellBounds.lean](ShellBounds.lean) establish cancellation by grouping terms with fixed $a+b$. [Row.lean](Row.lean) and [RowReserve.lean](RowReserve.lean) control incomplete sums. [Polar.lean](Polar.lean) reconstructs the original deficit from three prefixes. [Variation.lean](Variation.lean) controls all signs using the mixed bounds. The kernel `mix` is three times the symmetric trilinear form, so its Lean bounds $9/20$ and $54$ give $3/20$ and $18$ in the statement above.

## What remains conditional

**General factor 2.00069.** The theorem `Peng.Fourier.peng_200069` in [FourierCertificate.lean](FourierCertificate.lean) takes the explicit premise `CompactScalar`. All 36 Fourier rows and 12,706 ordinates are part of the Lean definitions. Lean proves the quadratic form is nonnegative, the pairwise comparison, the diagonal reserve and the reduction of all tails to the compact test. The missing assertion is

```lean
∀ r s : ℝ, 1 < r → r ≤ 5000 → -3 ≤ s → s ≤ 5 → 0 ≤ margin r s
```

[ChordBridge.lean](ChordBridge.lean) also proves that a finite cover with valid curvature and endpoint inequalities suffices. The construction of this cover with its concrete inequalities is still open in Lean. The included [Arb verification](arb.log) establishes the numerical part externally. It does not supply a proof term. Running [FourierData.py](FourierData.py) regenerates the two data modules from the exact decimal strings and checks the certificate hash and the clamp bounds.

**Factor 2 for at most 103 entries.** [SupportGroup.lean](SupportGroup.lean) proves the group inequality with coefficient 0.535 by exact polynomial arguments. [SupportEdge.lean](SupportEdge.lean) and [SupportPay.lean](SupportPay.lean) prove the edge and payment estimates. [Support.lean](Support.lean) combines them. The theorem `Peng.Support.support103_of_plans` requires `Plans103`, which asks for a valid split and a funded plan on each support of size at most 103. The run construction, rank bounds and price verification needed to construct those witnesses have not been formalized here.

No result here settles the unrestricted factor 2.

## Replay

The project pins Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. In a clean checkout with Elan and access to the dependency cache, run

```sh
lake update
lake exe cache get
lake build Peng69
lake env lean Audit.lean
lake env lean standalone/PengCritical.lean
```

The recorded [build log](build.log) comes from a fresh project directory with prebuilt Mathlib and its packages on the Lean search path. The equivalent direct compiler driver [replay.py](replay.py) needs `LEAN_PATH` to include the current directory and those dependencies. It compiles the 40 top-level modules in dependency order. [Audit.lean](Audit.lean) prints the main types and inspects 28 axiom lists. Only `propext`, `Classical.choice` and `Quot.sound` occur. An axiom list does not remove a hypothesis from a theorem’s type.

[standalone.py](standalone.py) combines the 20 modules for the critical-power proof. Compile the resulting file separately from the modular project to avoid duplicate declarations. The Arb check is separate and optional for Lean compilation.

```sh
python -m pip install -r requirements.txt
python -I verify.py
```
