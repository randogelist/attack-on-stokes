# Collatz density and prime transfer

The natural density $\delta_1$ of positive integers whose ordinary Collatz orbit reaches 1 exists. The [checked frontier theorem](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Main.lean#L258-L278) gives

$$
10^{-10^{10^{103}}}<\delta_1\le 1.
$$

**Does $\delta_1=1$?** This remains open. The frontier also proves that equality would imply that every positive start reaches 1. Its proof shows how even a single failure would force a positive density deficit.

[Read the main derivation](Prime-transfer-frontier.md) · [Check the assumptions](Inputs.md) · [Browse the Lean modules](../CollatzDeltaOne/PrimeTransfer)

## What has been checked

| Result | Scope | Source |
| --- | --- | --- |
| Existence and a positive lower bound | Leaner checked the central estimate with cutoff $2^{336}$ and rank $50\cdot2^{336}$. | [Central density](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/TowardOne/main.lean#L670-L680) · [Derivation](central/README.md) |
| Agreement on multiples of five | Leaner checked the equivalence with passing the finite pair test at arbitrarily large precision. One passing sample does not settle the limit. | [One root and the eight-start example](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Main.lean#L202-L253) |
| Prime and ordinary pair tests | Leaner checked the implications. Prime pairs require populated lists and a transfer estimate. Reconstruction requires two ordinary-clock limits. | [Precision, branch, gap and reconstruction](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Precision.lean#L13-L123) |
| Explicit obstruction on multiples of five | Paper argument with a finite check of 135 residue classes. | [Section 4](Prime-transfer-frontier.md#4-a-quantitative-test-on-the-multiples-of-five) |
| Smaller cutoff $3\cdot2^{332}$ and decimal exponent **102** | Paper refinement. The rational checks cover the constants. The full argument awaits formalization. | [Section 5](Prime-transfer-frontier.md#5-separate-window-widths-for-the-two-groups-of-bits) |

Here the decimal exponent is the innermost exponent in the displayed bound. A smaller exponent improves the lower bound. Even the proposed improvement remains extremely small.

## Reading guide

| Note | Main question | Offline copy |
| --- | --- | --- |
| [Frontier constants](Prime-transfer-frontier.md) | How narrow must the disagreement bound be to rule out a failure through a given $N$? | [HTML](Prime-transfer-frontier.html) |
| [Deterministic pairing](Prime-transfer-pairing.md) | Can one prescribed partner per starting value recover the relevant clock statistics? | [HTML](Prime-transfer-pairing.html) |
| [Arithmetic tests](Prime-transfer-arithmetic.md) | What does a deficit force in the three-factor sieve and the indexed Euler product? | [HTML](Prime-transfer-arithmetic.html) |
| [Critical moment](Prime-transfer-moment.md) | How do late successes contribute at the critical exponent? | [HTML](Prime-transfer-moment.html) |

The [inputs and notation](Inputs.md) identify the assumptions used by each argument. The [earlier derivations](history/README.md) follow the progression from the initial endpoint review to the window estimates. Each historical note describes its own source revision. Open the HTML copies in a browser after downloading the folder to read the equations offline.

## Reproduce the finite calculations

Run from this directory using Python 3 with assertions enabled. These commands use the standard library. The pairing audit visits every positive start below $2^{23}$ at the largest default scale and takes longer than the other checks.

~~~sh
python central/check.py
python Prime-transfer-frontier.py
python Prime-transfer-pairing.py
~~~

* [Prime-transfer-frontier.py](Prime-transfer-frontier.py) checks the scalar estimates and the injection into multiples of five, then reads [the measured pairs](Prime-transfer-pairing.csv) and reproduces [the combined table](Prime-transfer-frontier.csv).
* [Prime-transfer-pairing.py](Prime-transfer-pairing.py) regenerates the pairing CSV on standard output. To try the smallest scale, pass the single argument 12.
* [central/check.py](central/check.py) checks the earlier coefficient stages and the fourth-power arithmetic of the central bound.

At scale $m=22$, every tested start eventually reached 1, while 1,409,696 of the 4,194,304 starts in the full interval missed the late deadline. A missed deadline by itself gives no evidence that the start fails forever.

## Evidence boundary

These notes record the 30 December 2026 calculations. The source links above pin the reported Leaner work checks to revisions f51f3f92103d and 9bd5072857da. The corresponding targets are CollatzDeltaOne.Positive.TowardOne.main and CollatzDeltaOne.PrimeTransfer.Main. The reported frontier axiom list consists of propext, Classical.choice and Quot.sound. The theorem statements retain their hypotheses. The release includes the analysis, arithmetic code and selected public summaries. Private job logs and local build artifacts are excluded. Publication adds no new Lean run or independent certification.
