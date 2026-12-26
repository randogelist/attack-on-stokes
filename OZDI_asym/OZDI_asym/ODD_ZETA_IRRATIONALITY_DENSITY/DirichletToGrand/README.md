# From Dirichlet GRH to Grand RH

[Grand RH residual bound · R09](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt) is the B-Tier companion to [this Lean module](main.lean). It studies whether full Dirichlet GRH supplies the arithmetic bound required for the remaining rows. **WX01 and WX02 are open.**

## Conditional Lean results

[SquareIndex and ResidualBound](main.lean#L76-L107) are equivalent under the stated continuation and boundary hypotheses. [The implication for the selected Grand family](main.lean#L108-L118) also requires the family cover, reflection and prime continuation data. The new results in R09 are on paper and have no Lean verification.

## Where the arithmetic stands

| Question | B-Tier result |
|---|---|
| Which tests recur together? | [Sections 72–77](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L4950-L5300) derive pairwise returns under full Dirichlet GRH. At each sufficiently large base, eleven rational choices suffice for each specified pair. The choice can depend on the pair. |
| What would close WX01? | [Section 78](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L5301-L5383) reduces the remaining estimate to $T(j)<1$ for arbitrarily large $j$. [Sections 79–80](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L5384-L5591) give an equivalent power saving on the number of large splitting-prime deficits. |
| Which levels pass all three tests? | [Section 81](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L5592-L5621) covers levels 64–68 at every fixed tower field and 64–72 in the cubic under full Dirichlet GRH. Unbounded levels are still needed. |
| How long are the cubic passing blocks? | [Sections 63–65](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L4291-L4510) derive recurrent blocks under full Dirichlet GRH and give a longer sufficient block in (149). |
| How does the Gaussian test compare? | [Sections 66–67](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L4511-L4679) give the two-sample criterion (157). [Section 71](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L4888-L4949) proves a smaller separation and treats ten fixed cubic levels. |
| What remains for the cubic norm form? | [Sections 68–70](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L4680-L4887) control the two weighted counts. The first centered logarithmic moment of one class remains open. |

The [dependency register](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L5622) separates [WX01](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L5715) for finite-image factors from [WX02](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L5798) for the other residual rows. The numbering is local to this note.

## B-Tier companions

- [Conductor returns](../../../../DAI/Conductor_Returns.md) supplies the optional subsequence in section 77.
- [Compact prime tests](../../../../DAI/AHVRPNT_Compact_Tests.md) supplies the moving width used in section 79.
- [Polynomial zero sampling](../../../../DAI/Polynomial_Zero_Sampling.md) extends the shifted-square calculation to polynomial indices and recovers total nearest multiplicity. Applying it to a row still requires the analytic identification of that row.
- [Gaussian prime runs](../../../../DAI/Gaussian_Prime_Runs.md) treats each number field directly. Section 5 supplies the consecutive-increment estimate for individual runs in R08 §67.
- [Dedekind integer moments](../../../../DAI/Dedekind_Integer_Moments.md) gives another test for each field using prime-ideal powers and recovers joint splitting statistics.

These are paper derivations. The [Dirichlet conductor criterion](../../../../DAI/Dirichlet_Conductor_Averages.md) concerns the input to this reduction. The estimates for WX01 and WX02 still have to be proved.
