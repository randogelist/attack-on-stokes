# Stage 01 · Frozen arithmetic spine

The endpoint is `URHConditional.PartA C`, definitionally
`∀ r M : ℕ, ∃ m : ℕ, M ≤ m ∧ URHConditional.Pass (C r) m`.
No change to the signed floors, unit lower triangular factors, strict
pivots, or cofinal quantifiers is permitted in this scope.

Use the original `URHConditional.Spine.Grid` and `URHConditional.main`
from c14ed95cd112d99ff918f6ec51745e0ef6c44a69 and
`URHConditional.Spine.Registry` from e6d85eb1e21e62b71a5c1d999e2b5c8b30248c4b.
The fixed application is `PartA (Registry.full P)` with its original
eight tagged sectors, coefficient digits and zeta anchor of bias 60.
The parameter P must realize the intended four represented sectors.
The alternative S01Core.Full catalogue is outside this freeze.

Use S01Core's Eliminate, Forms, Stability and Descent from the snapshot
b380425c06373a32e5bdfa93058a950a60424a9c for rational matrix comparison.
The wrapper is URHStage01.main, built in urh-cx-reciprocal. The library
is opt-in. The project main branch, Lean 4.33.0 and native E-02 worker
are retained. Provider reference 286f544daf68c3dbb0aba5f3493f105d92157d78.

The exact target is StageOne.Goal P. The reduction StageOne.stage01_iff_signs
uses explicit row size bounds. StageOne.stage01_of_signs takes the same
bounds and the integer inequalities. The zeta and primitive character
specializations of the equivalence have no size premises. The underlying
all-size signs remain a mathematical obligation, including at zeta.
A successful work check of the implications gives no closure marker for
the target. This freeze specifies interfaces, not final certification.
