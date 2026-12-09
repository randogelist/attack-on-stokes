# Montgomery declaration spine

Public targets:

```text
MontgomeryTheoremPackage.MONTGOMERY_MAXIMAL_PNT
MontgomeryTheoremPackage.MONTGOMERY_WX01_CLOSED_CONDITIONAL_CLOSURE
```

Machine index: [`ENDPOINTS.json`](ENDPOINTS.json).

## Active frontier

| ID | Interface | Status | Role |
|---|---|---|---|
| AX01 | `AX01_AHVRPNT` | frozen | AHVRPNT carrier |
| AX02 | `AX02_RH` | frozen | RH carrier |
| WA01 | `WA_MONTGOMERY_UNIFORM_BOUNDARY` | theoremically derived from WA04 | sharp two-sided boundary |
| WA02 | `WA_MONTGOMERY_POSITIVE_RECURRENCE` | open exact WA | positive recurrence |
| WA03 | `WA_MONTGOMERY_NEGATIVE_RECURRENCE` | open exact WA | negative recurrence |
| WA04 | `WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL` | open exact WA | low-zero envelope + uniform tail |
| WX01 | compatibility namespace only | CLOSED | aliases WA04 and transports theoremically to WA01 |
| WX02 | positive recurrence provider | open WX | supplies WA02 |
| WX03 | negative recurrence provider | open WX | supplies WA03 |

## WX01 closure

The former WX01 definition was circular at the provider level: its structure
contained `WA01` directly.  It has been replaced by WA04, which exposes
independent quantitative data:

```text
block : R -> R
amplitude : R -> R
-amplitude <= block <= amplitude
amplitude <= 1/(2*pi) + o(1)
normalizedPrimeError = block + o_uniform(1)
```

Lean proves:

```text
WA04 -> WA01
```

so the active conditional chain is now

```text
AX01 + AX02 + WA04 + WX02 + WX03
                  |
                  v
             WA01 + WA02 + WA03
                  |
                  v
        MONTGOMERY_MAXIMAL_PNT
```

The mathematical upper-bound frontier has therefore moved from an opaque WX
node to the exact A-Tierable WA04 statement.  WA04 itself is not derived from
the current generic AX carriers; doing that requires a concrete explicit-formula
or affine-tail theorem rather than a proposition wrapper.

## B-Tier indexed derivations

Canonical package index: [`../../B-Tier.txt`](../../B-Tier.txt).

The current open endpoint dossiers are:

```text
MB01  WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL/B-Tier.txt
MB02  WX02_MONTGOMERY_POSITIVE_RECURRENCE_PROVIDER/B-Tier.txt
MB03  WA02_MONTGOMERY_POSITIVE_RECURRENCE/B-Tier.txt
MB04  WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER/B-Tier.txt
MB05  WA03_MONTGOMERY_NEGATIVE_RECURRENCE/B-Tier.txt
```

The B-Tier reduction identifies two substantive ordinary frontiers: the sharp
uniform high-zero tail (WA04) and one retained positive weighted phase-recurrence
witness (proposed WA05). The negative ordinary face is then a theoremic cubic
sign-transfer target rather than an independent recurrence conjecture.
