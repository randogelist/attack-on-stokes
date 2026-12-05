# Grand RH: Euler/Taylor coefficient exchange

Prepared source only; native verification pending. The already successful
V6 revision and the active immutable V7 audit are unchanged.

For n>=2 let W_n=|Lambda_pi(n)|/n^(5/4) and
a_(k,n)=Lambda_pi(n)n^(-3)L_k^(1)(5 log n).
The V6 finite binomial majorant gives
 |a_(k,n)| <= (5/4) 5^k W_n n^(-1/2)
             <= (5/4) 5^k W_n.
For n<2 fullPrimeTerm is zero. Consequently, if sum W_n is finite,
the absolute double sum of a_(k,n) w^k is bounded by
 (5/4)/(1-5|w|) sum W_n
on |w|<1/5. This ordinary absolute convergence permits exchange of
the entire Taylor series and prime sum without RH-level cancellation.

The universal scalar generating formula needed by the receiving proof is
 sum_{k>=0} L_k^(1)(x) w^k = exp(-x w/(1-w))/(1-w)^2  (x>=0).
On paper it follows by inserting the defining finite polynomial,
exchanging the absolutely convergent binomial/exponential double sum,
and using
 sum_{k>=j} choose(k+1,j+1) w^k = w^j/(1-w)^(j+2).
The last identity is the shifted binomial geometric series; Mathlib
has the corresponding hasSum_choose_mul_geometric_of_norm_lt_one.
The finite binomial majorant also proves the absolute convergence of
this scalar double sum for |w|<1/5. Its Lean proof is deliberately left
as the explicit ScalarLaguerreExpansion input for the next batch.

The exact Euler logarithmic derivative at s=3 gives the local germ
 (Q'/Q in Cayley coordinates - F'/F)/5 =
 sum_{n>=2} Lambda_pi(n)n^(-3)
   exp(-5 log(n) w/(1-w))/(1-w)^2.
This normalization follows from s(w)=3+5w/(1-w) and
s'(w)=5/(1-w)^2. The EulerCayleyGerm field must be provided for the
actual automorphic L-function; it does not assert a growth estimate.

GrandRHEulerTaylorExchange prepares the global coefficient majorant,
absolute summability, Fubini exchange and uniqueness of the actual
Taylor germ. Given the scalar generating formula, ordinary Euler
germ, absolute moment, pole-aware continuation and analyticity of the
pole-factor logarithmic derivative at the center, it derives the
previous PrimeLaguerreIdentity interface. Analyticity of the genuine
regularized logarithmic derivative is inherited from the continuation
and germ equality, not assumed anew.

The scalar generating formula remains to be formalized. The actual
universal automorphic data and Euler germ, absolute moment and
universal arithmetic cancellation remain external. No new custom
axiom, placeholder, dependency change or unconditional RH inhabitant
is introduced. This candidate is kept separate from the active V7
audit; no new native request is created in this batch.
