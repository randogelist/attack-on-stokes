# AN02 — Smooth-slab calibration

**Status:** B-Tier paper derivation complete; native formalization pending.

[Indexed derivation](B-Tier.txt) · [Endpoint register](ENDPOINTS.json)

The exact existing `Ramanujanse.SmoothSlabCalibration` proposition is the target. The key refinement is the H3 reference tail in the native H1 error equation:

```text
H3 reference control
  -> H1 tail O(N^-2)
  -> squared residual O(N^-4)
  -> D_N' <= C(D_N+D_N^3)+A/N^4
  -> H1 error O(N^-2)
  -> H2 error O(N^-1) by finite-cutoff inverse estimate
  -> signed physical production convergence
  -> exact AN02 reciprocal drift calibration
```

| Endpoint | Obligation |
| --- | --- |
| AC01 | Exact canonical error and smooth slab |
| AC02 | Two-extra-derivative tail contraction |
| AC03 | Quartic inverse-cutoff residual |
| AC04 | Refined native cubic error inequality |
| AC05 | Quantitative small-forcing bootstrap |
| AC06 | Finite-cutoff H2 inverse lifting |
| AC07 | Physical enstrophy and signed power convergence |
| AC08 | Reciprocal drift calibration |
| AC09 | Literal AN02 assembly |

No Ramanujan assumption is used. The existing conditional receiver may consume the AN02 theorem once formalized. The only remaining substantive conjectural junction on that route is WX01-AN (analytical exclusion); the actual automorphic-family realization also remains to be formalized. Prior native passes do not certify these new paper derivations. No Lean compilation or new axiom declaration.

Source inspected: `511c84215ef992ac4c2483be9421e6884958293a`. Provider observed: `286f544daf68c3dbb0aba5f3493f105d92157d78`. No goal or pin change.
