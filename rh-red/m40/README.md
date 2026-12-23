# M40 on prescribed inputs

[Leaner 1](https://github.com/randogelist/test/actions/runs/51427380090/job/158911278104) checked [`GPArithmetic.M40.allYes_of_dirichlet`](../ba089/BA089/Main.lean) for all $q\ge2$ and $n\ge0$. The hypothesis is Dirichlet GRH. Each pair gets a fresh tape. The result covers both parities.

[Lean proof guide](../ba089/README.md) · [Axiom reports](../ba089/AXIOMS.txt) · [Endpoint manifest](ENDPOINTS.json)

## The machine and the input

Write
$$
U_q(t)=\prod_{\substack{1\le j\le t\\qj+1\text{ prime}}}(qj+1)^{t-j},
\qquad A=U_q(2n^2),\quad B=U_q(n(n+q))^4.
$$

The supplier writes the denominator $2^A$ in unary followed by a bar and one row containing $2$, a colon, $B$ and a final bar. The codes are `001` for a unary mark, `010` for a bar and `011` for a colon. The head starts in state zero on the first input bit. The tape extends in both directions with blank bit zero.

The [transition table](GIGA_GP_40.tsv) has 40 working states, two terminal labels and 80 binary rules. The [block moves](simulation_40.tsv) describe the effect of those rules on three-bit cells. [Binary.lean](../RHRed/GIGAGP/M40/Binary.lean) defines the machine and [Blocks.lean](../RHRed/GIGAGP/M40/Blocks.lean) proves its local moves. [Singleton.lean](../RHRed/GIGAGP/M40/Singleton.lean) proves acceptance for inputs with denominator $2^a$ and row $(2,e)$ when $a\le e$. The [direct reduction](../weakpnt/RHRedWeakPNT/M40/Direct.lean) applies that result with $a=A$ and $e=B$.

The input supplier computes the products. On a blank tape the machine reaches YES in 11 steps. The theorem concerns the supplied inputs and asserts no enumeration or converse.

## The proof

The [RR endpoint map](UniversalRR-to-M40.md) explains the primitive expansion and the meaning of its shift parameter. The [paper proof](GRH-RR-M40-B-Tier.md) gives the analytic and arithmetic argument. The [even-sample calculation](EVEN_SAMPLES.md) follows the Lean implementation. It recovers the mass from $s=2$ and the odd moments from $s=4,6,\ldots$.

The [version with explicit finite comparisons](../ba089/BA089/Main.lean) uses the standard three axioms. The GRH-only version also uses Lean's native evaluator for 20,041 comparisons.

## Reproduce the finite checks

From `rh-red/m40` run the commands below.

```sh
node check-table.cjs
python check-bridges.py
python rr-margins.py
node ../m149/check-weights.cjs
```

The first command compares the 80 instructions with the Lean source, simulates all 55 block moves and checks 80 small singleton inputs, the blank tape and an empty table with denominator two. The second checks the rational correction identities. The remaining commands check the 98 margins and the bounded prime-product comparisons. These scripts can be run independently of the Lean build.
