# Zeta(7): fixed-depth Euler residue equivalence

Status: PREPARED_SOURCE, with static mathematical and API review only.
No native elaboration, kernel audit, final certification, or unconditional
irrationality claim. This batch is based on source revision
8e9372ff1cc673a56f32db865649b5f43b3ead41 and retains the package's Lean 4.33.0
and exact Mathlib db584cd6d46c92f209a44c0f1c829460d327499d foundation.

## Modules and endpoints

| Module | Prepared result |
| --- | --- |
| `OddZetaConditional.FactorialSeparation` | A small factorial tail fixes its first denominator; irrationality is equivalent to cofinal separation by more than `1/(k+2)`. |
| `OddZetaConditional.Zeta7EulerEnclosure` | Repaired candidate classical enclosure of the actual Mathlib zeta value. |
| `OddZetaConditional.Zeta7DiagonalEuler` | Exact diagonal residue reduction and the factorial width bound. |
| `OddZetaConditional.Zeta7DiagonalEquivalence` | Both directions of the fixed-depth and residue equivalences. |

The new capstone declaration types, in namespace
`AttackOnZeta.Zeta7DiagonalEquivalence`, are:

```lean
ZETA7_DIAGONAL_EULER_IFF :
  DiagonalEulerCertificate ↔ Irrational (oddZeta 3)

ZETA7_COFINAL_EULER_IFF_DIAGONAL :
  CofinalEulerCertificate ↔ DiagonalEulerCertificate
```

`ZETA7_DIAGONAL_RESIDUE_IFF` expands the diagonal certificate into the exact
integer inequalities below. The source supplies proof bodies, with no new
axiom or unfinished proof term. These are candidate declarations, not
verified exports. The original Euler checker and its definitions are unchanged.

## 1. Universal factorial-tail theorem

For a real x, define

    TailSmall(x,K) := for every k >= K, some integer b satisfies
      |k!*x-b| <= 1/(k+2).

The source proves the candidate equivalence

    TailSmall(x,K) <-> K!*x is an integer.

To derive the forward implication, choose integer witnesses b_k and write
e_k=k!*x-b_k. The integer b_(k+1)-(k+1)b_k has absolute value at most

    (k+1)/(k+2) + 1/(k+3)
      = 1 - 1/((k+2)(k+3)) < 1.

It therefore vanishes. The ratios b_k/k! are constant on the tail, and
the error bounds force x=b_K/K!. The reverse implication follows because
K! divides k! whenever K<=k. This argument also covers K=0.

Consequently:

    Irrational(x) <-> for every N, some k>=N satisfies
      1/(k+2) < |k!*x-z| for every integer z.

The forward direction uses irrationality as its premise. It cannot provide
an independent proof of this separation property for zeta(7).

## 2. Fixing the truncation depth

The existing Euler definitions give, for J>=0,

    Q_J=(J!)^7, D_J=63*2^J*Q_J, W_J=64*Q_J,
    L_J=A_J/D_J, U_J=(A_J+W_J)/D_J,
    L_J <= zeta(7) <= U_J,
    U_J-L_J=64/(63*2^J).

At J=k*k the factorial-scaled width plus the checker margin is

    k!*(U_J-L_J) + 2^(-k*k)
      = (64*k!+63)/(63*2^(k*k)) < 1/(k+2),  for k>=2.

The strict inequality is equivalent to

    (k+2)*(64*k!+63) < 63*2^(k*k).

At k=2 it reads 764<1008. If H_k denotes its left side, then
H_(k+1)<(k+2)*H_k, while k+2<=2^(2*k+1); induction proves the bound.

Whenever k!*zeta(7) has distance greater than 1/(k+2) from every integer,
the complete diagonal enclosure lies in one integer cell with margin
2^(-k*k). Thus eulerCheck(k,k*k)=true. Conversely, cofinal passing checks
contradict every rational denominator by factorial clearing.

This establishes the on-paper equivalence

    Irrational(zeta(7))
      <-> for every N, some k>=max(N,2) passes eulerCheck(k,k*k).

The equivalence is about cofinal success. It does not assert that every
individual passing pair (k,J) also passes when J is replaced by k*k.

## 3. Exact residue statement

For each k put

    B=2^(k*k), Q=((k*k)!)^7, F=k!, A=A_(k*k), D=63*B*Q,
    R=(F*A) mod D, with 0<=R<D.

Euclidean division gives F*A=b*D+R for the checker's canonical cell b.
Its two integer inequalities reduce exactly to

    63*Q <= R <= (63*B-64*F-63)*Q.

Both bounds are inclusive. Subtraction is in the integers, with no natural
truncation. This finite equivalence needs no zeta hypothesis.

Therefore the full paper-level endpoint is

    Irrational(zeta(7))
      <-> for every N, some k>=max(N,2) satisfies
            63*Q_k <= R_k <= (63*2^(k*k)-64*k!-63)*Q_k.

The unresolved research obligation is an independent proof of these bounds
for arbitrarily large k. Neither a finite example nor the equivalence itself
supplies that proof.

## 4. Native check scope

Full integration target:

    package: attack-on-zeta
    target: +OddZetaConditional.Zeta7DiagonalEquivalence:leanArts

An isolated generic target is
`+OddZetaConditional.FactorialSeparation:leanArts`.
No compiler request is created by this source batch. Execution requires the
applicable explicit E: worker assignment and exact immutable source binding.
No assistant-local Lean/Lake/kernel execution or explicit hashing was used.
The project goal, provider pin, original checker, and existing receipts retain
their prior scope. A future native work pass would remain distinct from final
certification and from proving the open arithmetic certificate.
