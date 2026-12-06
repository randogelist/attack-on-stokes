# Zeta(7): AHVRPNT, prime residues, and the remaining carry theorem

Status: B-Tier paper derivations. The prime congruences, denominator bounds,
and exact reductions below have mathematical proofs in this note; they
have not been added to the Lean target. Cofinal nonzero carries remain
OPEN. No new native request, axiom admission, or certification is recorded.

The existing carry target passed at source
bf3cac4811d409d24602932ced722f83a1ec6bd5:
[native observation](ZETA7_CARRY_NATIVE_WORK_PASS.json).
This note preserves that evidence and the existing project goal.

## 1. The actual sequence and the proposed prime route

Let x=zeta(7), and use the exact Euler lower endpoints already formalized:

$$
L_J=\frac{64}{63}\sum_{n=1}^{J}\frac{H_6(n)}{n\,2^n},
\qquad
t_k=\left\lfloor k!L_{k^2}+\frac12\right\rfloor,
\qquad
\Delta_k=t_{k+1}-(k+1)t_k.
$$

Here H_m(n) is the positive rational recurrence from
[Zeta7PositiveEuler.lean](../OddZetaConditional/Zeta7PositiveEuler.lean).
The carry proof uses the same L_J, not a substitute approximation.

For every prime p>=3, the elementary integer identity gives

$$
\boxed{\Delta_{p-1}\equiv t_p\pmod p.}
$$

Therefore the following is a sufficient stronger target for the original
cofinal-carry condition:

$$
\boxed{\text{For arbitrarily large primes }p,\quad t_p\not\equiv0\pmod p.}
\tag{P}
$$

Indeed p-1 is then an arbitrarily large index with nonzero carry. The
passed receiver supplies a successful diagonal checker at p-1 or p.

The existing finite certificate gives t_5=121, hence t_5 mod 5=1.
This verifies one seed only. Condition (P) is not asserted and is not
claimed equivalent to unrestricted cofinal nonzero carries.

A natural prime-weighted formulation is

$$
W(X)=\sum_{\substack{3\le p\le X\\p\ {\rm prime}}}
(\log p)\,\mathbf1_{p\nmid t_p}.
$$

Condition (P) is equivalent to W(X) tending to infinity. A positive
proportion estimate W(X)>=cX along an unbounded sequence would suffice,
but is substantially stronger.

Finite Fourier orthogonality also gives the exact identity

$$
\mathbf1_{p\nmid t_p}
=1-\frac1p\sum_{h=0}^{p-1}
\exp\!\left(\frac{2\pi i h t_p}{p}\right).
$$

Thus an AHVRPNT route would need to control these particular arithmetic
phases, whose moduli and coefficients both depend on p.

## 2. A proved prime congruence for the Euler endpoints

For a prime p, let Z_(p) be the rationals with denominator coprime to p.
Congruences in this section are taken in that ring.

**Lemma.** If p>7 is prime and p<=J<2p, then

$$
\boxed{v_p(L_J)=-7,\qquad
p^7L_J\equiv\frac{32}{63}\pmod p.}
\tag{1}
$$

**Proof.** The harmonic recurrence has the finite expression

$$
H_m(n)=
\sum_{1\le i_1\le\cdots\le i_m\le n}
\frac1{i_1\cdots i_m}.
$$

This follows by splitting the tuples according to whether the last index
is n, giving precisely H_m(n)=H_m(n-1)+H_(m-1)(n)/n.

For n<2p, the only possible multiple of p among 1,...,n is p. Every summand of
H_6(n) therefore has p-adic valuation at least -6. At n=p the unique
summand of valuation -6 is p^(-6), so

$$
p^6H_6(p)\equiv1\pmod p.
$$

In p^7 L_J, every summand with n<p vanishes modulo p. Every summand with
p<n<=J also vanishes, because n is a p-adic unit and H_6(n) has valuation
at least -6. Only n=p survives:

$$
p^7L_J\equiv\frac{64}{63\,2^p}
\equiv\frac{32}{63}\pmod p,
$$

where the second equality uses Fermat's congruence 2^p=2 mod p.
The surviving residue is nonzero for p>7, proving the exact valuation.

In particular, when p>k, multiplication by k! does not remove this pole:

$$
v_p(k!L_J)=-7.
$$

This proves nonintegrality of the lower endpoint. Rounding that endpoint
can still produce a multiple of p; statement (1) does not prove (P).

## 3. What prime counting proves about denominators

Write L_J=a_J/b_J in lowest terms, with b_J>0, and put

$$
P_{k,J}=\prod_{\max(k,7,J/2)<p\le J}p.
$$

By (1), the reduced denominators of both L_J and k!L_J are divisible
by P_(k,J)^7. At J=k^2, the prime number theorem gives

$$
\log P_{k,k^2}=\left(\frac12+o(1)\right)k^2.
$$

Consequently,

$$
\boxed{
\log\operatorname{den}(L_{k^2}),
\ \log\operatorname{den}(k!L_{k^2})
\ge \left(\frac72+o(1)\right)k^2.
}
\tag{2}
$$

This is an actual asymptotic consequence of prime distribution for the
present Euler family. It uses only the classical prime number theorem;
no stronger AHVRPNT hypothesis is required.
[Primary reference for PNT](https://dlmf.nist.gov/27.12).

For comparison, if M_J=lcm(1,...,J), then

$$
b_J\mid63\cdot2^J M_J^7.
$$

Every denominator in H_6(n) divides M_J^6, and the additional factor n
divides M_J. The geometric weights clear with 2^J.

## 4. The actual remainder is too large for naive denominator clearing

The gamma-integral representation behind the passed Euler enclosure gives

$$
R_J=x-L_J=
\frac{64}{63\cdot720\cdot2^J}
\int_0^1\frac{(-\log u)^6(1-u)^J}{1+u}\,du.
\tag{3}
$$

For J>=1, restrict the integral to
[1/(4J),1/(2J)]. On this interval,

$$
-\log u\ge\log(2J),\qquad
(1-u)^J\ge1-Ju\ge\frac12,\qquad
\frac1{1+u}\ge\frac12.
$$

The interval length is 1/(4J), so

$$
\boxed{
\frac{(\log(2J))^6}{11340\,J\,2^J}
\le R_J\le\frac{64}{63\,2^J}.
}
\tag{4}
$$

The upper bound is the existing enclosure. In particular
log R_J=-J log 2+O(log J).

Combining (2) and (4),

$$
\liminf_{k\to\infty}
\frac{\log(b_{k^2}R_{k^2})}{k^2}
\ge \frac72-\log2>0.
$$

Hence b_(k^2) x-a_(k^2)=b_(k^2)R_(k^2) tends to infinity.
Clearing the reduced denominators of these particular Euler approximants
therefore does not produce small nonzero integer linear forms.

This concerns this direct construction. It does not rule out specially
chosen linear combinations, other approximants, or a successful carry
argument with a separate residue theorem.

## 5. Why the first prime congruences do not determine the rounding

Put P=P_(k,J). By (1), b_J=P^7 B with gcd(B,P)=1, and

$$
a_J\equiv
\frac{32}{63}\,B\left(\frac Pp\right)^7
\pmod p
\qquad(p\mid P).
$$

These congruences determine a residue class for a_J modulo P.

For a proposed equality x=A/k!, the remainder numerator would be

$$
n=A b_J-k!a_J.
$$

Modulo P, its class is independent of A because P divides b_J.
Meanwhile the enclosure permits an interval of numerator length

$$
k!b_J\frac{64}{63\,2^J}.
$$

At J=k^2 this length divided by P is at least a constant times
P^6 2^(-J), whose logarithmic growth rate is 3-log2>0.
Thus that interval contains integers in every residue class modulo P
for sufficiently large k. These first-order CRT constraints alone cannot
exclude the interval. Higher or joint information is not ruled out.

The quotient residue needed by the actual computation is more explicit.
With the existing integer numerator A_J and denominator D_J, define

$$
N_k=2k!A_{k^2}+D_{k^2},\qquad Q_k=2D_{k^2}.
$$

For every integer p>=2, Euclidean division proves

$$
\boxed{
t_k\bmod p=
\left\lfloor
\frac{N_k\bmod(pQ_k)}{Q_k}
\right\rfloor.
}
\tag{5}
$$

Indeed write N_k=pQ_k q+r with 0<=r<pQ_k, and divide by Q_k.
The resulting quotient is pq+floor(r/Q_k), with the latter term in
{0,...,p-1}. Congruences for A_(k^2) modulo p alone do not supply (5).

## 6. An exact shrinking interval for zero carry

Define the computable rational quantities

$$
s_k=\left\{k!L_{k^2}+\frac12\right\},\qquad
\varepsilon_k=(k+1)!
\bigl(L_{(k+1)^2}-L_{k^2}\bigr).
$$

Positivity of the Euler coefficients and the enclosure give

$$
0<\varepsilon_k\le
\frac{64(k+1)!}{63\,2^{k^2}}\longrightarrow0.
$$

Since k!L_(k^2)+1/2=t_k+s_k, direct substitution yields

$$
\boxed{
\Delta_k=
\left\lfloor (k+1)s_k-\frac{k}{2}+\varepsilon_k\right\rfloor.
}
\tag{6}
$$

Therefore

$$
\boxed{
\Delta_k=0
\iff
\frac{k/2-\varepsilon_k}{k+1}
\le s_k<
\frac{k/2+1-\varepsilon_k}{k+1}.
}
\tag{7}
$$

This interval has width exactly 1/(k+1) and center
1/2-epsilon_k/(k+1). The original cofinal-carry obligation is exactly
that the explicit residues s_k escape these intervals arbitrarily far out.
No equidistribution assertion is assumed.

## 7. The inspected AHVRPNT interface and the remaining implication

The standing project input is
[AHVRPNT_UNCONDITIONAL](https://github.com/randogelist/attack-on-stokes/blob/83fbd25120a447a6c1cc495365f60dfbdf655bbf/attack-on-zeta/OddZetaConditional/Donors/SharpAHVRPNT.lean).
It reconstructs the critical-line zero statistic for every fixed primitive
Dirichlet character and compactly supported continuous test function.
It is a user-admitted hypothesis in that donor file.

The separately published
[AHVRPNT theorem](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPNT.lean)
has an explicit ArithmeticHilbertVectorResolvent premise. Its
[BoundaryPrimeEstimate interface](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeReconstruction.lean)
bounds the truncation error by

$$
C_{\chi,K}(\sqrt{\log X})^5e^{-\sqrt{\log X}}
$$

uniformly over each fixed compact height set K. The constant may depend
on the character and K. The weighted estimate also carries the L1 norm
of the test. This is useful quantitative approximation control.
It is not silently added as a consequence of the standing donor endpoint.

The prime phases in Section 1 depend on t_p and the varying modulus p.
Neither inspected statement supplies a bound for W(X), or a readout
identifying the residues in (7) with a statistic to which its limit applies.
The older
[small-circle minor-arc admission](https://github.com/randogelist/attack-on-stokes/blob/83fbd25120a447a6c1cc495365f60dfbdf655bbf/attack-on-zeta/OddZetaConditional/Zeta7SmallCircle.lean)
also remains an explicit open input; its name does not make it an AHVRPNT
consequence.

This is not merely a cutoff-precision issue. The ordinary Euler product
already gives the exact prime-power representation

$$
\log x=\sum_p\sum_{m\ge1}\frac1{m p^{7m}}.
$$

For an integer X>=2, put

$$
P_X=\sum_{2\le n\le X}\frac{\Lambda(n)}{n^7\log n}\in\mathbb Q.
$$

Then

$$
0<\log x-P_X\le\sum_{n>X}n^{-7}\le\frac1{6X^6}.
$$

Thus an arbitrarily large freely chosen cutoff beats any prescribed
tolerance. Likewise, qualitative AHVRPNT convergence allows choosing
a cutoff separately for each fixed test and tolerance. Neither fact
gives a lower separation from the arithmetic centers log(t_k/k!).
The missing step is such separation, or the direct residue nonvanishing
in (P) or (7).
[Euler product reference](https://dlmf.nist.gov/25.2#E11).

There is a relevant precedent for prime-distribution irrationality:
[Erdos, Sur certaines series a valeur irrationnelle (1958)](https://users.renyi.hu/~p_erdos/1958-19.pdf)
proves irrationality of the factorial series with nth-prime numerators
using an arithmetic distribution argument. Applying a comparable mechanism
here requires deriving a suitable property of these actual Euler carries;
replacing them by prime numerators would change the constant.

## 8. Outcome and next mathematical target

Established on paper in this batch:

- The prime-index carry identity and its sufficient prime-residue target.
- The exact congruence (1) for the actual positive Euler endpoint.
- Prime-forced denominator growth and the lower remainder bound.
- The limitations of the corresponding first-order CRT information.
- The exact quotient-residue formula (5) and zero-carry interval (7).
- The precise scope of the inspected AHVRPNT approximation interfaces.

Still open: an arithmetic argument proving W(X) is unbounded, or proving
cofinal escape from (7), without assuming the desired irrationality.
The stronger prime-indexed target is a proposed route, not a replacement
of the original cofinal-carry objective.

No unconditional zeta(7) irrationality proof, new Lean work pass,
theorem-level axiom audit, final certification, database admission,
or published binary follows from this paper batch.
