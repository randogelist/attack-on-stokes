# Quartic shortcut lift

**Paper argument and finite integer checks only.** This construction has no
Lean proof here. It does not change the unconditional Lean endpoint. The
shortcut map is $H(x)=x/2$ on even inputs and $H(x)=(3x+1)/2$ on odd
inputs, as in the local shortcut chain. All lengths below count shortcut
steps.

## Proposed bound

Suppose $s\ge2,\ b,d\ge1,\ bd\ge s+2$ are integers. Put

$$
 T=3^s,\qquad q=3^b+1,\qquad D=12d+1,\qquad P=27T^4=3^{4s+3}.
$$

For each $y$ with $3\nmid y$, the construction gives positive $x$ and
a length $n$ with

$$
 x\equiv y\pmod P,\qquad H^n(x)=4,\qquad n<2\cdot3^{s+b+12d+1}.
$$

Thus for precision $3^N$, take
$s=\max(2,\lceil(N-3)/4\rceil)$,
$b=\lceil\sqrt{12(s+2)}\rceil$, and $d=\lceil(s+2)/b\rceil$.
The exponent of 3 in the length bound is $N/4+O(\sqrt N)$.

## The inverse chain

Choose $0=L_0<L_1<\cdots<L_D$, write $A_i=2^{L_i}$, and set

$$
 S=\sum_{i=0}^{D-1}3^{D-1-i}A_i,\qquad
 x=\frac{4A_D-S}{3^D}.
$$

If $x$ is integral then all reverse steps are integral. Indeed, reducing
the numerator modulo 3 gives
$A_{D-1}(4\cdot2^{L_D-L_{D-1}}-1)\equiv0$.
Cancel the unit $A_{D-1}$, divide by 3, and repeat with the shorter
chain. Starting with $x_D=4$, the resulting relations are

$$
 3x_{i-1}+1=2^{L_i-L_{i-1}}x_i,\qquad x_0=x.
$$

Every predecessor is positive and odd because the gap is positive and the
division is exact. One odd step and $L_i-L_{i-1}-1$ even steps give
$x_i$. Hence $n=L_D$.

A doubling adjustment at precision $3^p$, $p\ge1$, takes any unit to
any other in fewer than $4\cdot3^{p-1}$ doublings by the local
`turn` lemma in [Lifts.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/Lifts.lean). Equivalently, 2 has order $2\cdot3^{p-1}$
modulo $3^p$. This follows by cubing from $v_3(4-1)=1$, since for
$3\mid z$ with $z\ne0$, $v_3((1+z)^3-1)=v_3(z)+1$. In particular
$R=2^T$ satisfies $v_3(R+1)=s+1$, because $R\equiv-1\pmod3$ and
$R^2=4^T$. Thus $u=(4^T-1)/3$ has valuation $s$.

Choose the internal baseline exponents as specified below. After their
maximum possible padded endpoint, choose $L_D$ by a doubling adjustment
so that

$$
 4A_D\equiv S+3^D y\pmod{3^D T}.
$$

The right side is a unit due to the last summand of $S$. This gives an
integer baseline $x\equiv y\bmod T$. Neither $L_0$ nor $L_D$ changes
during the subsequent lifts.

## A finite cubic expansion

Increasing internal $L_i$, $1\le i<D$, by $2T3^i a$, $a\ge0$,
subtracts $A_i F_i(a)$ from $x$, with

$$
 F_i(a)=\frac{(4^T)^{3^i a}-1}{3^{i+1}}.
$$

It is an integer by the same cubing identity. Put $C=2u-3u^2+6u^3$
and $E=u^2-3u^3$. Then

$$
 2F_i(a)\equiv Ca+3^{i+1}Ea^2+3^{2i+1}u^3a^3\pmod{27T^4}.
$$

For $a>0$, expand $(1+3u)^k$ with $k=3^i a$. The first three
terms after removing the constant and multiplying by $2/3^{i+1}$ are
$2ua+3u^2a(k-1)+3u^3a(k-1)(k-2)$, giving the formula. For $4\le r\le k$
the individual term is
$2\cdot3^{r-1}u^r a\binom{k-1}{r-1}/r$, with valuation at least
$rs+r-1-v_3(r)\ge4s+3$. Indeed $r-1-v_3(r)\ge3$ for $r\ge4$,
by checking $4,5$ and using $3^{r-3}>r$ for $r\ge6$.
The case $a=0$ is immediate. Also $v_3(C)=s$ and $v_3(E)=2s$.

## Three layers

Use $d$ blocks of each kind, consecutively from index 1. A block starting
at $i$ has a base exponent $B$, offsets $h_tT+e_t$, and a single
digit $0\le m<q$. Its baseline is $L_{i+t}=B+h_tT+e_t$ and its
perturbation is $2T3^{i+t}v_tm$. Each row lists slots in increasing $t$
starting at zero.

| Layer | Offsets | Multipliers $v_t$ | Old modulus $U$ | New modulus $V$ |
|---|---|---|---|---|
| Low | $0$ | $1$ | $T$ | $3T^2$ |
| Middle | $0,2,T+4,2T$ | $3,3,1,1$ | $3T^2$ | $27T^3$ |
| High | $T,2T,4T,6T,7T+2,21T,24T$ | $27,27,9,3,3,1,1$ | $27T^3$ | $27T^4$ |

Define the integer polynomials

$$
 M_r(X)=\sum_t 2^{e_t}X^{h_t}3^{(r-1)t}v_t^r.
$$

Write $\Delta$ for the amount subtracted from $x$ by a block.
The expansion above yields

$$
 2\Delta\equiv 2^B\big[
 C M_1(R)m+3^{i+1}E M_2(R)m^2
       +3^{2i+1}u^3M_3(R)m^3\big]\pmod P.
$$

In each layer $v_3(CM_1(R))=v_3(U)$ and both nonlinear terms vanish
modulo $V$.

* **Low.** All moments equal 1. The quadratic valuation is at least
  $2s+i+1$, the cubic at least $3s+2i+1$.
* **Middle.** $M_1=(X+1)(X+15)$, with $R+15$ a unit.
  $M_2=9+108+144X+27X^2$ vanishes at $-1$.
  The quadratic valuation is at least $3s+i+2$, the cubic at least
  $3s+2i+1$. Both are at least $3s+3$ because $i\ge1$.
* **High.** Direct expansion at $-1$ gives the coefficients below.
  A blank means the coefficient is unnecessary.

| Polynomial | Constant | Linear | Quadratic |
|---|---:|---:|---:|
| $M_1(-1+X)$ | 0 | 0 | $-60$ |
| $M_2(-1+X)$ | 0 | 0 | |
| $M_3(-1+X)$ | 0 | | |

Since $v_3(-60)=1$ and $v_3(R+1)=s+1>1$, the high linear moment
has valuation exactly $2s+3$. The other moments have valuations at
least $2s+2$ and $s+1$, respectively. Thus the quadratic and cubic
terms have valuations at least $4s+i+3$ and $4s+2i+2$, both at least
$4s+3$.

## Digit choice

For each layer fix a unit $w$, normally 1. The block at place
$j=0,\ldots,d-1$ has $2^B\equiv wq^j\bmod 9T$, available by a
doubling adjustment since $q$ is a unit. Each ratio $r=V/U$ is one of
$3T,9T,T$ and divides $9T$. Define the common unit modulo $r$

$$
 c\equiv w\frac{CM_1(R)}{U}\,2^{-1}\pmod r.
$$

The total subtraction for this layer is congruent to
$Uc\sum_j q^jm_j\pmod V$. Given the current $x\equiv y\bmod U$, take
the least nonnegative representative

$$
 z\equiv ((x-y)/U)c^{-1}\pmod r.
$$

Because $r\le9T\le3^{bd}<q^d$, its $d$ base-$q$ digits exist and
give the desired $x\equiv y\bmod V$. Contributions are additive in the
original chain formula, so using these disjoint blocks successively reaches
$P$. Integrality persists throughout.

## Strict ordering and length

The offsets strictly increase for $T\ge9$. Within each block,
$3^t v_t$ is nondecreasing. In particular the middle list is
$(3,9,9,27)$, and the high list is
$(27,81,81,81,243,243,729)$. Thus every digit choice preserves strict
order within each block.

Starting just above the previous maximum possible endpoint, use **turn**
modulo $9T$ to choose $B$. This increases the previous maximum by at
most $12T$ before offsets. Each block's last offset is at most $24T$,
and its last multiplier is 1. The padding for a block ending at index $i$
is therefore at most $2T3^i(q-1)$. Summing over the $3d$ blocks and
bounding the sum over their endpoints by all internal indices gives

$$
 \max L_{D-1}\le108dT+2T(q-1)\sum_{i=1}^{D-1}3^i
 =108dT+T3^b(3^D-3).
$$

The final doubling adjustment, started one step above that maximum, adds
at most $4T3^{D-1}$. Since $108d\le3^{D-1}=3^{12d}$ for $d\ge1$
and $5<3^{b+1}$, this gives

$$
 L_D\le108dT+T3^b(3^D-3)+4T3^{D-1}
      <2T3^b3^D=2\cdot3^{s+b+12d+1}.
$$

## Reproducing the checks

Run `python -B quartic.py` here with Python 3.9 or newer and assertions
enabled. Only the standard library is needed. The script uses fixed-seed
random inputs, units next to powers of three, and forced digits near
carries. It checks every individual digit of every block and exhausts the
canonical layer values $0\le z<r$ for the tested plans. It does not
enumerate all target classes.

The full-padding tests use $d=1,2,3$ and $b=\lceil(s+2)/d\rceil$.
Even small examples have enormous binary exponents. To replay their exact
orbits the script stores a signed sum of powers of two over a power of
three. At each odd step it checks integer divisibility and parity, cancels
the constant term of $3x+1$, and verifies divisibility by the entire
power of two for the indicated run. It checks that the final expression
is exactly 4. This verifies the actual shortcut dynamics without expanding
every intervening even integer.

Two additional tests per $s$ materialize ordinary Python integers.
For these tests $d=1$, and the reserved digit caps are reduced to the
specific digits being tested. The script tries all possible high layer
scales $w$ modulo $9T$ to find a short valid chain. It first chooses
the terminal exponent for integrality, advancing one period modulo $3^D$
if needed to make the start a unit, then derives a compatible target. The
ordinary lifting routine must reconstruct the same digits and chain.
For the first test, digits $(1,1,0)$, it applies each individual shortcut
step. For the second, digits $(1,1,1)$, it applies the odd steps and
checks the even runs by exact shifts on the full integers.

| $s$ | Target modulus | Full-padding orbit tests | Individual steps | Steps with even runs batched |
|---:|---:|---:|---:|---:|
| 2 | $3^{11}$ | 348 | 10,246 | 9,576,184 |
| 3 | $3^{15}$ | 396 | 28,125 | 28,725,939 |
| 4 | $3^{19}$ | 444 | 45,048 | 86,138,490 |

All checks passed in the recorded run. The table counts tests, including
possible repeated target classes. The finite computations provide checks
on the paper argument only. A Lean implementation still needs the inverse
chain, binomial remainder, moment cancellation, digit assembly, and length
estimates.
