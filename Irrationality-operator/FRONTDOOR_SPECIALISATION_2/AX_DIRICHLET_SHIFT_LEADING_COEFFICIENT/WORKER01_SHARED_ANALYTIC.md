# Shared AX03 / AX04 analytic supplication

Status: PREPARED_UNCOMPILED. No new native submission in this source batch.

The two remaining local inputs of the worker-01 reduced AX03 assembly are
supplied by the already frozen AX04_CubicMajorant and AX04_InnerComparison
contracts. The shift-term identity, finite norm comparison and finite HasSum
transport prove the exact existing AX03_SUBAX_02 and AX03_SUBAX_03.

The new theorem ax03_worker01_of_ax04_inner_estimates retains only those
two shared AX04 inputs. AX04 does not import this provider, so there is no
module cycle. Once AX04 proves those estimates, the same suppliers can
discharge both AX03 and AX04. AX04_DigitNorm is not needed by AX03.

Only new uniquely named source files are introduced. The existing AX03
and AX04 owner proof files, public interfaces and capstone are unchanged.
All source candidates need matching native work checks; do not infer
closure from the reduction. The original worker-01 SUBAX04 request
fdsp2-ax03-support-01-65bf3817b5ff is observed in progress. No duplicate
or concurrent worker-01 submission is made by this source batch.

Future independent target:
+FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.Worker01SharedAnalytic_uncompiled:leanArts
Package: Irrationality-operator
Worker: leaner-e-01
Provider pin: 286f544daf68c3dbb0aba5f3493f105d92157d78.
Foundation: Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
