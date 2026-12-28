# Progress on Peng's sharp cubic convolution inequality

Research notes for [Sai Peng, Problem 3.4](https://arxiv.org/pdf/2606.27606#page=7). The [Lean package](../../Peng/README.md) proves the critical-profile result. The general 2.00069 theorem requires `CompactScalar`, and the support-103 theorem requires `Plans103`. The paper arguments and external checks below do not discharge those premises in Lean. The unrestricted factor 2 remains open.

| Scope | Result | Argument |
|---|---|---|
| Every finitely supported nonnegative sequence | **2.00069**, with an explicit positive remainder | [Two-variable Fourier bound](PROOF.md) |
| At most 103 positive terms, with arbitrary gaps | **2**, with a strict remainder on nonzero inputs | [Progressions and rank bounds](Support103/PROOF.md) |
| $U_n=n^{5/3}x_n$ nonincreasing, or total rises at most 1/400 of total drops | **2**, with a strict remainder on nonzero inputs | [Cancellation on prefixes](Critical/PROOF.md) |
| Additional sufficient tests | Conditional criteria for **2**, with examples and limitations | [Harmonic extension](Harmonic/HARMONIC.md) |

Relative to [the previous 2.002927 bound](https://randogelion.xyz/research/peng/), the new unrestricted estimate removes 76.43% of the excess above two. Its proof uses a nonnegative quadratic form with frequencies in the logarithms of both index and amplitude. It does not depend on the earlier walk certificate, on the progression result, or on the critical-power argument.

## What to try for the exact constant

Section 3 of the critical-power note expands the deficit on three truncated power laws of different lengths. Every such mixed term is strictly positive and bounded above by an absolute constant. General inputs give a signed sum of these terms. Estimating the signed sum while keeping the cancellation between adjacent lengths is a concrete remaining problem.

The last section of the Fourier proof rules out reaching 2 by adjusting its kernel alone. The last section of the critical-power proof shows why the harmonic estimate can lose a logarithmic amount even on sequences where the true deficit stays bounded.

## Verification

The full checks were run with Python 3.14.6 on Windows. The first two commands use python-flint 0.9.0. The remaining three use only standard Python. Run from this directory, with assertions enabled.

```text
python -m pip install -r ../../Peng/Lean/requirements.txt
python -I ../../Peng/Lean/verify.py
python -I replay192.py ../../Peng/Lean/certificate.json
python -I Support103/verify.py
python -I Critical/polynomials.py
python -I Harmonic/plateau.py
```

The [96-bit check](../../Peng/Lean/arb.log) and [192-bit check](replay192.log) use the same [certificate](../../Peng/Lean/certificate.json) and arithmetic library. The 192-bit replay needs the explicit certificate path shown above. The second uses higher precision, wider interpolation error bounds and a different partition in the amplitude variable. Both must print **full proof**, **PASS** and the rational number 200069/100000. The optional block range in the programs can also run a partial check, which does not suffice.

The other three checks verify the integer tables for the support proof, the polynomial coefficient signs for the critical-power proof and two examples of the harmonic criterion respectively. The three check logs are beside their scripts. The search for Fourier weights is unnecessary for verification.

The [manifest](SHA256SUMS.txt) covers the unchanged files in this directory. The shared inputs and 96-bit checker live in [Peng/Lean](../../Peng/Lean/).

## How the Fourier data were found

With the proof's notation, fix trial values of $r$ and $z$. The two factors in (3) are affine in the ordinates of $h$ and the nonnegative frequency weights. The right side before squaring is linear in $1/L$. The condition $XY\ge N^2$, $X,Y\ge0$, is equivalent to the cone constraint $\|(X-Y,2N)\|_2\le X+Y$. We maximized $1/L$ on a coarse mesh, added amplitude ratios near violations and used the dual coefficients to select additional cosine frequencies.

With the frequencies and weights fixed, solving for the outgoing ordinate gives the lower bound
$$
 h(r)\ge\sup_{s\in\mathbb R}
 \left(\frac{N^2}{u+v e^{-2s}/r}-\frac{2e^{2s}}{r^2}
       +\frac{4e^s F(\log r,s)}r\right).
$$
A numerical iteration on a finer mesh proposed the ordinates. The final target includes slack for interpolation and rounding. The verification proves the inequality directly over the continuum. There is no claim of numerical optimality.
