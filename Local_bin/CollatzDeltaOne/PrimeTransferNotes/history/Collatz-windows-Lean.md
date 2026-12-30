# Lean results for the Collatz windows argument

> Historical checkpoint from December 2026. See the [frontier and current evidence](../README.md) for the later bounds.

For the project's ordinary Collatz map, let $C(X)$ count the positive integers up to and including $X$ whose orbit reaches 1. The code counts with the exclusive endpoint $X+1$.

The full namespace is `CollatzDeltaOne.Positive.Windows`.

## Unconditional natural density

[Windows.natural_density](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/main.lean#L68) proves

$$
\lim_{X\to\infty}\frac{C(X)}{X}=\delta,\qquad
10^{-10^{10^{218}}}<\delta\le1.
$$

[Windows.main](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/main.lean#L62-L64) gives the sharper unrounded inequality

$$
\delta\ge\frac{1}{16\mu\,2^{2\cdot3^{q-1}}},\qquad
\mu=\tfrac12\log(4/3),\quad q=50\cdot 2^{718}.
$$

The formal proof leaves the value of the density open. It gives no uniform bound on the time needed to reach 1.

* [Origins](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Origins.lean) counts disjoint blocks. With at most $K$ nonzero carries, at least $7K$ out of $8K$ starting positions work. The weighted average loses a factor of $8/7$.
* [Band](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Band.lean) combines the phase estimate in the repository with 91 pairs and the regular weight interval around $199i/250$. This works from $i\ge 2^{382}$.
* [Energy](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Energy.lean) bounds the discrepancy for lengths at least $3^{128}$. [Rate](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Rate.lean) uses 50 terms in the cap and the length comparison $t+1\le 101d$ for $d=\lfloor t/100\rfloor$.
* [Shorter](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Shorter.lean) uses the ninth moment to bound the histogram with seven powers and to retain five at the median cutoff. The bit budget is $151+9\cdot382=3589\le 5\cdot718$. The final rounding uses $25\cdot2^{718}\le10^{218}$.

## Stronger conditional result

[Windows.reduced_of_spectrum](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/main.lean#L53-L59) yields $\delta>2^{-351368\cdot3^{150000}}$ **if both inputs below hold**.

1. [PersistenceInputs](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Persistence.lean#L36) requires suitable arrays at $T=3{,}000{,}000$ and $h=1{,}546{,}000$. The initial mean must exceed $0.44$, and the one-step losses must satisfy the stated finite partial-sum bounds.
2. [Spectrum](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Spectrum.lean#L21) requires a set of distinct positive integers reaching 4 after $351368\cdot3^{150000}$ steps with exactly $175684$ odd departures, whose centered residue counts have every normalized Fourier coefficient bounded by $3^{175684-948693}$ in absolute value.

[Characters](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Characters.lean) proves normalized Parseval. The payoff identity, the error bound from the spectrum, propagation from the persistence estimates and projection of the nodes into the predecessor count are checked. Neither the existence of the required persistence arrays nor the spectral estimate for the actual paths has been established here.

The original [window argument](Collatz-windows.md) used 179,000 windows. The theorem `minimum_windows` proves that 175,684 is the smallest integer satisfying the specific budgets $5n\le27k$ and $n\ge k+773000+9$. The choice $n=948693$ works since $16000<3^9$. This optimization requires the spectral estimate at the new parameters.

## Earlier checked stages

| Window in the attenuation estimate | Decimal exponent | Leaner 01 |
| --- | ---: | --- |
| 108 pairs | 235 | Run 52847048495 |
| 96 pairs | 229 | Run 52847906724 |

Each exponent $m$ denotes a lower bound of $10^{-10^{10^m}}$. Reducing $m$ raises the lower bound. The number of pairs used in these unconditional estimates is independent of the number of windows in the conditional proof.

## Verification

[Source revision](https://github.com/randogelist/attack-on-stokes/commit/ed5f21430c220039643252769339823130f8853b) · Leaner 01 job · Scheduler request

Source commit `ed5f21430c220039643252769339823130f8853b` was checked on Leaner 01. The build finished successfully with 8,803 Lake jobs, including cached dependencies. The native target was `+CollatzDeltaOne.Positive.Windows.main:leanArts` in `Local_bin/CollatzDeltaOne`. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for the printed endpoints. An axiom report does not discharge a theorem's hypotheses.
