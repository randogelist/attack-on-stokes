# Dyadic square sieve — a two-input B-Tier reduction

Status: complete on-paper specialized sieve argument; partial Lean proof
candidates, not compiled or certified. The existing three-input receiver
is retained without weakening the conclusion.

## 1. Literal weight construction

For z>=1 put D={1<=d<=z : d odd and squarefree}, G=sum_(d in D) 1/d.
For m in D put y_m=mu(m)/(mG). Define

    w_d = d * sum_(m in D, d|m) mu(m/d) y_m   (d in D).

These are exactly oddSquarefreeWeight in FiniteSquareSieve.lean.
D contains 1 and is closed under divisors. Since mu(m)^2=1 on D,
w_1=1. Since |mu(k)|<=1, sum |y_m|=1, and |w_d|<=d, we have
sum_(d in D)|w_d|<=z^2. The Lean source contains proof candidates for
these weight facts.

## 2. Finite square majorant

Let q=2^t, r<q, Y=X/q and A={1<=n<=X : n=r mod q}.
Every prime p>z in A has (sum_(d in D,d|p) w_d)^2=1.
Thus the number of primes in A is at most z plus the sum of these
squares over A. The number of n in A divisible by d and e equals
Y/lcm(d,e)+epsilon_(d,e), |epsilon|<=1: lcm(d,e) is odd and coprime
to q, so CRT gives exactly one residue modulo q*lcm(d,e), and any
integer interval of X consecutive integers has residue count
differing from X/(q*lcm(d,e)) by at most 1.

Expanding the square sum, with absolute error bounded using
the signed pair coefficients, gives

    #primes(A) <= z + Y Q(w) + (sum |w_d|)^2,
    Q(w) = sum_(d,e in D) w_d w_e / lcm(d,e).

FiniteSquareSieve.lean contains the general finite expansion, row-error
majorization, and large-prime majorant proof candidates. The exact CRT
row-count lemma is still open in Lean.

## 3. Exact diagonalization of the explicit weights

For r in D, finite Mobius inversion on the divisor order gives

    sum_(d in D, r|d) w_d/d
      = sum_(m in D, r|m) y_m sum_(r|d|m) mu(m/d)
      = y_r.

Indeed, the inner divisor sum is 1 if m=r and 0 otherwise.
The intermediate divisors belong to D by divisor closure. Using
gcd(d,e)=sum_(r|d,r|e) phi(r) and 1/lcm(d,e)=gcd(d,e)/(de),

    Q(w) = sum_(r in D) phi(r) (sum_(d in D,r|d) w_d/d)^2
         = sum_(r in D) phi(r) y_r^2
         <= 1/G.

The last step uses phi(r)<=r and mu(r)^2=1. Hence

    #primes(A) <= Y/G + z^4 + z.

The pinned Mathlib SelbergSieve.lean contains general quadratic-form
diagonalization, and Nat.sum_totient and ArithmeticFunction Moebius
inversion are already available. The exact weight-energy inequality for
this local finite divisor set is a remaining Lean proof obligation,
not a new global axiom.

## 4. Elementary harmonic denominator

Every positive odd n has a unique factorization n=a b^2 with a odd
squarefree and b odd, obtained by separating even and odd exponents
in prime factorization. Therefore

    sum_(n<=z,n odd) 1/n
      = sum_(a in D) (1/a) sum_(b odd, a b^2<=z) 1/b^2
      <= 2G,

because sum_(b>=1) 1/b^2 <= 2 by the telescoping comparison
1/b^2 <= 1/(b(b-1)) for b>=2. Also H_odd(z)=H_z-(1/2)H_floor(z/2)
>= H_z/2 >= log(z+1)/2, the last inequality by the integral comparison
on [1,z+1]. Thus G>=log(z+1)/4.

Set z=floor(Y^(1/8)). Since q^2<=X and X>=2, Y>=sqrt X>1 and
z>=1. We get G>=log(Y)/32, z^4<=sqrt Y, z<=Y^(1/8).
Therefore #primes(A) <= 32 Y/log Y+sqrt Y+Y^(1/8) = O(Y/log Y).
The constant can be chosen uniformly for Y>=sqrt 2; e.g. log Y is
bounded by a constant times sqrt Y. Since log Y>=log X/2 and
log(2X)<=2 log X, this is O(X/(q log(2X))). This argument is valid
for every residue r, not just odd r, including q=1; the small-prime
term already includes 2. Thus it proves DyadicClassUpper on paper.

## 5. Residue-cover adapter

Summing the classwise estimate over R gives the exact arbitrary-cover
bound C |R| X/(q log(2X)). Dividing by the previously derived
pi(X)>=cX/log(2X) gives C' |R|/q. It is stronger than PrimeResidueUpper
with its extra 1/pi(X) term. DyadicSieveTransfer.lean contains a
source proof candidate for this adapter and the new receiving theorem.

Consequently at B-Tier the target follows from only the quantitative
2026 arXiv balanced-coalescence specialization and the fixed-window
variance rate. The variance itself remains a substantive analytical
input; this proof does not derive it from AHVRPNT or prove absolute
natural-density almost-boundedness.

## Native boundary

No new global axiom, sorry or admit. Three explicit proof obligations
remain to obtain an inhabitant of DyadicClassUpper in Lean:
(1) CRT residue row counts; (2) divisor inversion and energy bound;
(3) odd-squarefree harmonic lower bound and scalar cutoff absorption.
The B-Tier proof above supplies their construction, not a Lean pass.
Earlier native receipts and failures remain scoped to their revisions.
No new CI request or local Lean/Lake/kernel execution in this batch.

Pinned library references:
- [SelbergSieve.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/NumberTheory/SelbergSieve.lean)
- [Moebius.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/NumberTheory/ArithmeticFunction/Moebius.lean)
- [Totient.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Data/Nat/Totient.lean)
