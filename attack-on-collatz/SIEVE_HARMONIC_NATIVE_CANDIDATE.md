# Odd-squarefree harmonic denominator — source construction

The exact finite row-count bound is supplied by SieveCRT. This batch
adds proof candidates for the logarithmic denominator G_z used by
the same explicit sieve weights. The argument does not require the
asymptotic density of squarefree numbers.

Let O_z be the positive odd integers at most z, and D_z the odd
squarefree integers at most z. Strong induction removes a prime
square from each nonsquarefree odd n, giving n=a b^2 with a in D_z
and 1<=b<=z. Choose one such decomposition for each n. The choice
map into D_z times starts z is injective because its product a b^2
recovers n. Thus

    H_odd(z) <= G_z * sum_{b=1}^z 1/b^2 <= 2 G_z.

The square sum is bounded by the finite telescoping inequality
sum_{b=1}^z b^-2 <= 2-1/z for z>=1. Pairing each even index with
its preceding odd index gives H_z<=2 H_odd(z). The pinned Mathlib
Harmonic/Bounds.lean supplies log(z+1)<=H_z. Combining gives

    log(z+1)/4 <= G_z

for every natural z, including zero. No factorization uniqueness
theorem or additional prime-distribution premise is needed.

Source endpoint: native_oddSquarefreeHarmonic_log_lower.
Remaining sieve step: choose z=floor((X/2^t)^(1/8)) and absorb
the three scalar terms in the finite class budget uniformly for
(2^t)^2<=X and X>=2. The on-paper bound has already been derived.

All new proof bodies remain uncompiled. The R5 native request was
submitted against the earlier energy-only revision. No CI polling,
new global axiom, sorry, admit, local Lean/Lake/kernel run or
certification occurred.
