# Montgomery declaration spine

## Active ordinary semantic root

Compatibility name:

```text
WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
```

Optimized semantic name:

```text
WA07_MONTGOMERY_UNIFORM_CRITICAL_ORBIT_FUNCTIONAL_COMPARISON
```

Preferred exact source endpoint:

```text
MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_CANONICAL_DIAGONAL.Holds
```

The ordinary capstone is

```text
AX02_RH
+ WA07_MONTGOMERY_CANONICAL_DIAGONAL.Holds
+ explicit theorem-port support
-------------------------------------------------
MONTGOMERY_MAXIMAL_PNT
```

Machine index: `ENDPOINTS.json`.
Canonical analytical authority: `../../../montgomery/B-Tier.txt`.

## Canonical diagonal law

The tolerance is fixed to

```text
delta_n = 1/(n+1).
```

For every precision index `n`, the witness carries:

- one upper threshold after which the canonical positive-part Dini ratio is
  at most `delta_n`;
- one fixed face slack `>= n`;
- a cofinal family of face heights;
- at each selected height, either a dimension-free sparse
  Gonek--Montgomery witness or a compatible sparse Chen witness, with
  normalized face cost at most `delta_n`.

Prepared source proves exact equivalence with

```text
CriticalHighShellCanonicalDiniRatioLaw
AND
CanonicalFaceCoreSparseHybridScalarLaw.
```

Thus WA07 remains one semantic root; the upper and face laws are its two
optimized manifestations, not independent capstone inputs.

## Derived receiver interfaces

| ID | Interface | Current role |
|---|---|---|
| AX02 | `AX02_RH` | fixed ordinary hypothesis |
| WA07 | canonical diagonal orbit-functional law | sole open ordinary root |
| WA04 | low-zero envelope/tail | derived upper interface |
| WA05 | positive phase recurrence | derived face interface |
| WA01 | uniform boundary | derived from WA04 |
| WA02 | positive recurrence | derived from WA05 |
| WA03 | negative recurrence | derived from WA05 + cubic sign transfer |
| AX01 | AHVRPNT | retained for graded AM128 only |
| WX01--WX03 | compatibility | historical/derived compatibility layers |

## Current sharp research manifestations

Upper:

```text
CriticalHighShellCanonicalDiniRatioLaw
```

which is equivalent to the exact positive-part centered-pair Dini functional.

Face:

```text
CanonicalFaceCoreSparseHybridScalarLaw
```

which may choose at each selected cofinal height between:

```text
sparse bounded-independence Gonek--Montgomery localization
OR
sparse compatible-dependency Chen localization.
```

A structured sufficient GM donor is the mass-carrying bounded-independence
route, whose exact cost is

```text
2*omittedMass
+ (pi^4/(8*M^2))*retainedMass
+ (2*pi^3/(Y*gap))*retainedMass.
```

## Alternative shared-donor route

A stronger global logarithmic face-LI donor also proves upper pair-sum
rigidity. Then exact H4 collisions are Wick-bounded and the upper research
condition reduces to

```text
CriticalHighShellNonzeroMixingDiniLaw.
```

This is sharper on the upper side but uses a stronger face input than the
canonical sparse-hybrid endpoint.

## Compiled compatibility receiver

`AXWXReceiver.lean` retains the earlier compiled conditional chain and public
names for source-bound work-pass history. It is not the active semantic
frontier.

All canonical-diagonal and optimized WA07 files in this layer are currently
prepared source unless a separate native worker request establishes a
source-bound work pass. No final certification or publication is implied.


## Current WA07 authority

For ordinary Montgomery WA07 work, use:

`WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON/CURRENT_WA07_FRONTIER.md`

together with `ENDPOINTS.json.active_ordinary_root`.

These current surfaces supersede older donor-strength descriptions when a
historical section conflicts with the canonical diagonal / exact-Dini /
sparse-hybrid architecture.
