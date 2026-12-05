# GOLDBACH_ARITHMETIC_CERTIFICATE — B-Tier conditional route

Status: complete on-paper reduction to a single explicit arithmetic certificate.
The certificate is OPEN; Strong Goldbach is not proved. This is a supporting
Goldbach investigation and does not change the root MMSM/GGH goal.

## 1. Exact finite model

Let N >= 8 be even, I_N = {1,...,N-1}, and v(k) = log(k) if k is prime,
zero otherwise. The reflection Jv(k) = v(N-k) is a self-adjoint involution
for the Euclidean inner product on real functions on I_N. Define

    G(N) = <v,Jv> = sum_{p+q=N; p,q prime} log(p) log(q).

The sum is ordered, with the diagonal counted once. All summands are strictly
positive, so G(N)>0 is equivalent to existence of a prime pair.

For a mod 6, define L_a = #{k in I_N : k = a mod 6} and
A_a = sum_{p in I_N prime, p = a mod 6} log(p). All six L_a are positive.
Let P be the orthogonal projection onto functions constant on these six
classes, so (Pv)(k)=A_a/L_a when k=a mod 6. The reflection permutes these
classes by a -> N-a; L_a=L_(N-a) and PJ=JP. Write m=Pv, r=v-m.

Since m lies in range(P) and r in its orthogonal complement, both mixed
terms <m,Jr> and <r,Jm> vanish. Thus

    G(N) = M_N + <r,Jr>,
    M_N = <m,Jm> = sum_{a mod 6} A_a A_(N-a)/L_a.

Every term of M_N is nonnegative. Primes 5 and 7 are below N, so A_5 and A_1
are positive. If N=0,2,4 mod 6, respectively use the pairing 1+5, 1+1,
or 5+5. Therefore M_N>0 for every even N>=8, without an analytic threshold.

The ordinary prime number theorem in arithmetic progressions mod 6 implies
A_1,A_5 ~ N/2 and L_a ~ N/6. The remaining A_a are bounded (only primes
2 and 3 occur in nonunit classes). Consequently M_N/N -> 3 on N=0 mod 6
and -> 3/2 on N=2 or 4 mod 6. These asymptotics are optional and not used
in the conditional theorem.

## 2. Finite Fourier identity

For 0 <= j < N define the literal centered one-variable prime exponential sum

    T_N(j) = sum_{p<N prime} log(p) exp(2 pi i jp/N)
             - sum_{a mod 6} (A_a/L_a)
                 sum_{k in I_N, k=a mod 6} exp(2 pi i jk/N).

Equivalently T_N(j)=sum_{k in I_N} r(k) exp(2 pi i jk/N). Each residue
progression sum in the subtraction is a finite geometric sum. No prime
pair count appears in the definition of T_N or M_N.

Finite roots-of-unity orthogonality gives

    (1/N) sum_{j=0}^{N-1} T_N(j)^2
      = sum_{k,l in I_N; k+l=0 mod N} r(k) r(l)
      = sum_{k in I_N} r(k) r(N-k) = <r,Jr>.

The last step uses 2 <= k+l <= 2N-2. Taking real parts yields the exact identity

    G(N) = M_N - (1/N) sum_j [(Im T_N(j))^2 - (Re T_N(j))^2].

The energy difference, not the sum of absolute energies, is what must be
controlled. By Parseval the total centered Fourier energy divided by N is
||r||^2 = ||v||^2 - ||m||^2 ~ N log N (using the prime number theorem and
the above fixed-modulus asymptotics). The target signed difference is of
order N after division by N, or N^2 before division by N. Controlling the
total absolute energy at that scale cannot work.

## 3. Sole arithmetic certificate (OPEN)

Define the arithmetic defect

    C_N = (sum_j [(Im T_N(j))^2 - (Re T_N(j))^2]) / (N M_N).

All denominators are positive for every even N>=8.

GOLDBACH_CENTERED_FOURIER_CERTIFICATE:
There exists a real delta with 0 < delta <= 1 such that, for every even
N>=8,

    C_N <= 1-delta.

A concrete proposed stronger fixed-margin test is delta=1/2; no proof or
finite check of that fixed-margin test is claimed. The general certificate
does not quantify an unknown analytic threshold. The exact equality
G(N)=M_N(1-C_N) shows that the certificate is stronger than pointwise
Goldbach positivity: it supplies a uniform quantitative margin, not just
C_N<1. It is not a new unconditional axiom, and its arithmetic proof is
the substantive remaining difficulty.

## 4. B-Tier receiving theorem

Assume GOLDBACH_CENTERED_FOURIER_CERTIFICATE. For each even N>=8 the exact
identity gives G(N) >= delta M_N > 0. Hence N has a prime-pair representation.
The two remaining even integers are 4=2+2 and 6=3+3. This proves

    GOLDBACH_CENTERED_FOURIER_CERTIFICATE -> StrongGoldbach.

There are no further open analytic or finite-base prerequisites in this
formulation. If one instead restricts the certificate to N>B, all even
4<=N<=B must be covered by an independently verified finite base. For
B=4*10^18 one may cite the published computation:
https://sweet.ua.pt/tos/bib/4.12.html . It is not a native Lean certificate.

## 5. Relation to the project axioms

- A01 literal sharp AHVRPNT and A10 raw character PNT are possible tools for
  investigating T_N and the one-variable class masses. A10 retains its
  historical AHVR premise and character-dependent constants. Neither is
  known to bound C_N uniformly.
- HXY, HVR and Cayley motivate studying cancellation and reflection, but no
  transport theorem from their existing endpoint types to the Goldbach
  residual is asserted.
- A09 parity-energy identity is not required by the finite projection proof.
  It may be used separately to relate its character energies to G(N).
- No axiom equivalent to the target is introduced. The exact identities
  are proved on paper; the certificate remains an explicit open condition.
  This is a standard finite projection/Fourier argument specialized to the
  project, not a claim of a novel proof of Goldbach.

Source preparation only. No Lean compilation, kernel audit, certificate
verification, provider-pin change, or evidence promotion.
