# Ramanujanse dependency graph

```text
AX01: R14                     WA02: native signed commutator
    |                                  |
    v                                  v
WA01: Gram positivity             WA03: normalized stopped contract
    |                                  |
    |                                  v
    |                             WA04: barrier receiver
    |                                  |
    +----------------------------------+
                       |
                       v
            WX01: native signed barrier [OPEN]
                       |
                       v
            WA05: literal stopped witness
                       |
                       v
        RAMANUJAN_TO_STRONG_COMMUTATOR_BOUND
                       |
                       v
            WA06: not NSE_B_T3 (downstream)
```

SA01 supplies necessary physical energy/flux restrictions; SA02 supplies transfer no-go checks. The arrow into WX01 is an open construction, not a proved implication. WA04 is a receiver and does not supply its own hypotheses. No change to the global project goal.
