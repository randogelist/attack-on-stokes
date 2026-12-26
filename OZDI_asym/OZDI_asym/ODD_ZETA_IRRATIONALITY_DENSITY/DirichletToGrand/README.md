# From Dirichlet GRH to Grand RH

[Grand RH residual bound · R08](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt) is the B-Tier companion to [this Lean module](main.lean). It studies whether full Dirichlet GRH supplies the arithmetic bound required for the remaining rows. **WX01 and WX02 are open.**

## Conditional Lean results

[SquareIndex and ResidualBound](main.lean#L76-L107) are equivalent under the stated continuation and boundary hypotheses. [The implication for the selected Grand family](main.lean#L108-L118) also requires the family cover, reflection and prime continuation data. The paper calculations in R08 have no new Lean verification.

## Where the arithmetic stands

| Question | R08 result |
|---|---|
| How long are the cubic passing blocks? | [Sections 63–65](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L4259-L4478) derive recurrent blocks under full Dirichlet GRH and give a longer sufficient block in (149). |
| What would settle the finite-image case? | [Sections 66–67](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L4479-L4647) give the two-sample criterion (157). [Section 71](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L4856-L4917) proves a smaller separation and treats ten fixed cubic levels. |
| What remains for the cubic norm form? | [Sections 68–70](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L4648-L4855) control the two weighted counts. The first centered logarithmic moment of one class remains open. |

The [dependency register](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L4918) separates [WX01](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L5000) for finite-image factors from [WX02](../../../../DAI/Grand_RH_Residual_Cross_B-TIER.txt#L5073) for the other residual rows. The numbering is local to this note.
