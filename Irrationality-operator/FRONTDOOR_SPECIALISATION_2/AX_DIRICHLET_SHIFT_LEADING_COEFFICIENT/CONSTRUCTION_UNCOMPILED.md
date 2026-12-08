# AX03 initial construction

Status: PREPARED_UNCOMPILED. No Lean execution, native work pass, or certification.

Exact frozen receiver: `AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT` in
`main-endpoints/Endpoint_uncompiled.lean` (unchanged).

New candidate provider:
`NumberTheory.FrontdoorSpecialisation2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT_constructed_uncompiled`.

| Supplication | B-Tier derivation | Native foundation references |
|---|---|---|
| 01 LeastCoefficient | B03.1 | N01–N03; linearIndependent_iff, Finsupp.linearCombination_apply, Nat.find |
| 02 CubicMajorant | B03.2 | N04, N08–N10, N12; norm_le_one, Real.summable_one_div_nat_pow, Summable.tsum_eq_zero_add |
| 03 DirichletShiftExpansion | B03.3–B03.4 | N05–N11; LSeries.term, Complex.cpow_natCast, Summable.of_norm_bounded, hasSum_sum, HasSum.mul_left, HasSum.norm_le_of_bounded |
| 04 NormalizedRemainder | B03.5–B03.6 | N09–N12; HasSum.sub, hasSum_ite_eq, HasSum.norm_le_of_bounded |
| 05 EventualLowerBound | B03.7 | N13; tendsto_pow_atTop_nhds_zero_of_lt_one |

The full exact project-source anchors are in the existing B-Tier.txt. The proof
uses the real FDSP2 definitions, not an abstract replacement. For the residual,
the HasSum subtraction of a single leading atom replaces the finite-prefix
split from B03.5, with the same bound and no change of constants.
Supplication 03 additionally exposes ax03_value_uniform_bound for AX04.

The local imports are acyclic: the frozen interface depends on AX02;
supplications depend on that interface or earlier supplications; the new
construction imports them; SUB_PACKAGE_MAIN exposes the construction.
No change to the global FDSP2 conditional main theorem, other AX packages,
Lake configuration, foundation or provider pin.

Native elaboration is outstanding: especially Finsupp evaluation, exact
cast/power and norm algebra, finite HasSum congruence, and tactic availability.
The proof bodies are initial candidates, not verified Lean proofs. No new
research axiom or admitted proof placeholder is deliberately introduced.
