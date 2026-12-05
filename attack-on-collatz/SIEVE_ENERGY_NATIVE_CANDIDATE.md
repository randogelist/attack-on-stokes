# Exact finite sieve energy — source construction

The existing odd-squarefree weights are unchanged. The new SieveEnergy
module supplies proof bodies for divisor closure, the Mobius divisor sum,
the finite divisor interval, triangular readout, the totient diagonal
form and the explicit energy inequality.

For D = {odd squarefree d <= z}, G = sum_D 1/d, and
y_r = mu(r)/(rG), the exact readout is

    sum_{d in D, r|d} w_d/d = y_r.

The proof exchanges two finite sums. The intermediate Mobius divisor
interval is bijective to divisors of m/r, because D is divisor-closed.
For r,m in D its Mobius sum equals the Kronecker delta.

Using gcd(d,e) = sum_{r|d,r|e} phi(r), the lcm energy becomes

    Q(w) = sum_{r in D} phi(r) y_r^2 <= 1/G.

The last inequality uses phi(r) <= r and mu(r)^2 = 1.
The endpoint dyadicClassCount_le_energy_closed_budget now has only the
CRT row-count premise; the finite energy premise is discharged by a
proof candidate.

The independent sieve's import is reduced to FiniteReindex. The
DyadicSieveTransfer module explicitly retains its original analytical
import, so its public receiving theorem is unchanged. This allows a
separate finite-sieve work check without rebuilding the entire
analytical chain.

The exact CRT row count and harmonic denominator/cutoff absorption
remain to be formalized. The two-input B-Tier result remains conditional
on the quantitative 2026 coalescence specialization and the fixed-window
variance. This batch is uncompiled. No new global axiom, sorry, admit,
local Lean/Lake/kernel run, CI request, or certification is asserted.
