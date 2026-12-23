# PreLean pass 6 — O02 field identity is now explicit

## Exact source observation

The GIGA source `New.Data.AdmissibleData` defines the base through a
quadratic CM datum associated with prime `d`. Its data field is
`D.E := P.E D.s`, the cyclotomic CM extension attached to that base.
The associated conductor is `D.N₁ * P.d`.

The native GIGA certificate therefore concerns a fixed scalar and
prime-exponent table built over this CM/cyclotomic data.

The O02 target instead concerns `fieldWeight K` for the arbitrary
finite Galois field `K = (T.stage j).K`.

## Source correction made

`GIGAFieldEncoding` now explicitly contains:

    stageFieldEmbedding : ∀ j, admissible j →
      Nonempty ((dataAt j).E →ₐ[ℚ] (T.stage j).K)

The prime-row transfer receives this actual embedding as an argument.
This prevents the transfer theorem from concealing the fact that its GIGA
data and Dedekind field must be related.

Updated file:
`urh-giga-prelean/URHGIGAPreLean/GIGAFourthBridge.lean`.

## What this does not solve

An embedding of a cyclotomic CM field into an O02 stage does not by itself
give a lower bound for primes splitting completely in the larger stage.
Splitting in the larger field implies splitting in the subfield, but the
converse fails in general. Therefore the prime-row comparison still needs
a genuine quantitative argument for the larger field.

Also, a tower consisting only of cyclotomic/abelian fields cannot be
declared cofinal for arbitrary nonabelian finite Galois extensions.
The O02 tower must retain its genuine `Tower.occurs` property.

## Exact next proof target

Do not attempt the full `FourthAt` theorem directly. First derive a
field-level comparison lemma for an actual embedding `E → K`:

- identify which prime ideals of K lie above the GIGA-controlled prime
  readout in E;
- determine what additional splitting data are needed to ensure
  complete splitting in K;
- prove a lower bound with the full `[K:Q]` weight, not merely the
  subfield degree;
- then sum with the Riesz weights and recover the main term `N/2`.

If this comparison cannot be obtained from the GIGA certificate, then
O02 needs a different GIGA realization or a separate bridge theorem.

## Evidence

- `GIGAFourthBridge.lean` updated and read back.
- README and O02 field-realization audit published.
- No Lean compilation performed.
- `stageFieldEmbedding` is an explicit construction obligation, not a
  theorem derived from CX_GIGA_GP.
- Prime-row/Riesz comparison remains WX.
- No O02 or URH closure claimed.