# Native candidate R1 diagnostics and R2 repair

Request: universal-prime-monster-native-ddcb8a3e-e01-r1
Source: ddcb8a3e5cec4042f1ca701a0ae2af7c0fabd112
Worker: leaner-e-01
Run: 48172060604; attempt 1; job 147852502736
https://github.com/randogelist/test/actions/runs/48172060604/job/147852502736

Native terminal result: FINISHED, exit 1, 2026-12-08T22:05:07.694368+00:00.

Three provider modules built successfully: AX01 power-sum cancellation, AX03
fibre indicator, and AX07 balanced-power circuit. The exact unconditional
root and final work-check were not reached. Provider axiom readouts have
not yet been obtained; successful module builds do not certify them.

The only failed module is AX07 PowerImage_native_uncompiled. Two elaboration
errors were reported. First, simp normalizes the polynomial C 1 to 1 before
the intended degree lemma matches. Use an explicit change and direct
Polynomial.natDegree_X_pow_sub_C application. Second, broad simplification
of the membership conversion gives different multiset and finset shapes.
Use the pinned Finset.mem_def.mpr directly.

No contract, mathematical statement, conditional source, foundation,
cache policy, or worker assignment changes. This is a repaired source
candidate, not an unconditional native work pass or final certification.
