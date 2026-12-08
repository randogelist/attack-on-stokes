# RE-ZETA7: assembled strong conditional closure

Branch: main  
Target: Strong Conditional Closure candidate  
Status: paper proof assembly; not Lean-compiled  
Scope: actual canonical ZETA7 moment determinant and existing B11 receiver

## 0. Logical contract

This note assembles a conditional proof of
\[
\operatorname{Irrational}(\zeta(7)).
\]
The only conjectural inputs are the explicitly named research assumptions
RE-01 through RE-04 below. Every other implication is supplied by the
existing project receiver, exact finite identities, or the unconditional
Brun--Titchmarsh theorem.

This is Strong Conditional Closure, not an unconditional proof. None of
the RE assumptions states irrationality or assumes the final integer-
polynomial contraction.

## 1. Existing receiver and exact interface

For each index K, retain the actual rational affine moment determinant
Delta_K(X), its normalized polynomial F_K, its canonically primitive
integer polynomial Q_K, and the least positive coefficient denominator
L_K. Retain the exact canonical split
\[
L_K=L_{\rm large}(K)L_{\rm small}(K).
\]

The existing RecoveryClosureBridge endpoint
zeta7_irrational_of_constructed_moment_recovery constructs Q_K internally.
Its exact provider interface requires:

1. degree bound deg(Q_K) <= K and positive actual evaluation at zeta(7);
2. the exact canonical denominator split above;
3. arbitrary-slack analytic decay
   \[
   \log f_K\le-\left(\frac{25493}{72000}-\epsilon\right)K^2
   \]
   eventually for every epsilon>0;
4. sequences q_K, eta_K, a_K, e_K and a rational w satisfying
   \[
   0\le w<\frac{25493}{59940},
   \tag{1.1}
   \]
   eventual bounds
   \[
   a_K\le\frac{333}{400}+\epsilon,\qquad e_K\le\epsilon,
   \tag{1.2}
   \]
   the exact eventual readout
   \[
   \frac{\log L_{\rm small}(K)}{K^2}
   =a_K\log(q_K)(1-\eta_K)+e_K,
   \tag{1.3}
   \]
   and one cofinal supply
   \[
   0\le\log(q_K)(1-\eta_K)\le w.
   \tag{1.4}
   \]

The cofinal selection is made on positive indices before multiplication
by K^2. These are receiver hypotheses, not conclusions of this note.

## 2. Research assumptions

### RE-01 — weighted Kummer--Hankel Smith theorem
Name: RE_ZETA7_WEIGHTED_KUMMER_SMITH.

For the actual seventh Bernoulli moments
\[
M_n=(-1)^nB_{2n+2}\frac{(2n+7)!}{720(2n+2)!},
\]
ordinary and exceptional Kummer classes admit explicit finite-difference
and Smith certificates on admissible progressions
n=n_0+i(p-1)p^{e-1}. The certificate gives a dimension-uniform loss
bound for the actual degree-six weighted sequence. The proposed model
bound is
\[
v_p(\Delta^j M_{n_0})\ge e(j-6)_+,
\]
with every denominator and exceptional-index condition explicit.
A corrected stronger bound may replace this model.

The output concerns actual weighted Bernoulli blocks only. It is not
yet a theorem about the full determinant. Literature motivation is
Carlitz's Hankel congruences, Young's generalized Kummer congruences,
and Rosen's polynomial-index congruences. The weighted transfer is
the research content of RE-01.

### RE-02 — full harmonic-pencil Smith transfer
Name: RE_ZETA7_FULL_PENCIL_SMITH_TRANSFER.

For the actual pole-basis pencil
\[
B_K(X)=L_{u,K}+
\operatorname{diag}\bigl(d_{K,j}(X-b_{K,j})\bigr),
\qquad
b_{K,j}=H_j^{(7)}-\frac1{2j^7}+\frac1{6j^6},
\]
the local Smith certificates of RE-01 transfer to the coefficients of
the actual determinant. The output is an explicit uniform bound
\[
c_K(p)\le\mathfrak C_{K,p},
\qquad
c_K(p)=v_p(\operatorname{lc}\Delta_K)
-\min_i v_p([X^i]\Delta_K).
\]
The bound accounts for Bernoulli Smith costs, pole collisions,
Vandermonde factors, the harmonic diagonal, exceptional
von Staudt--Clausen classes, change-of-basis valuations, and canonical
primitive normalization. A polynomial-block rank estimate alone does
not satisfy RE-02.

### RE-03 — common cofinal aggregate recovery
Name: RE_ZETA7_COFINAL_AGGREGATE_RECOVERY.

Using the actual costs from RE-02 and the retained selector, construct
q_K, eta_K, a_K, e_K and a rational w on one unbounded set S such that
(1.1), (1.3), and (1.4) hold, together with (1.2).

This is a statement about the entire actual small denominator factor.
It includes both filter-prime and moving-prime contributions. A
non-vanishing moving-prime cost cannot be placed in e_K, because the
receiver requires e_K -> 0. Shrinking approximation widths or raw
leading-coefficient estimates do not establish RE-03.

### RE-04 — actual moving-prime profile and compatibility
Name: RE_ZETA7_MOVING_PROFILE_COMPATIBILITY.

The RE-02 bounds admit an actual nonnegative profile
\[
\Phi_K:[Z_K/K,1/5]\times G_K\to\mathbb R_{\ge0},
\quad G_K=(\mathbb Z/q_K\mathbb Z)^\times,
\]
such that
\[
c_K(p)/K\le\Phi_K(p/K,p\bmod q_K)
\quad(Z_K<p\le K/5).
\tag{2.1}
\]
Define
\[
I_K=\int_{Z_K/K}^{1/5}
\frac1{\varphi(q_K)}\sum_{a\in G_K}\Phi_K(x,a)\,dx,
\]
\[
V_K=\frac1{\varphi(q_K)}
\sum_{a\in G_K}\operatorname{Var}_x\Phi_K(\cdot,a).
\]
Require q_K=K^{o(1)}, V_K=K^{o(1)}, and an explicit compatibility
proof showing how the moving-prime contribution is included in the
same aggregate readout (1.3) and cofinal defect (1.4). RE-04 is not
merely a small principal-mean assertion; pointwise domination and
identification with the canonical denominator are required.

## 3. Unconditional transport lemma

The only prime-distribution input used here is the unconditional
short-interval Brun--Titchmarsh inequality: for (a,q)=1 and Y>q,
\[
\pi(x+Y;q,a)-\pi(x;q,a)
\le\frac{2Y}{\varphi(q)\log(Y/q)}.
\tag{BT}
\]

Assume (2.1), q_K=K^{o(1)}, and V_K=K^{o(1)}. Choose
\[
\delta_K=\frac1{(1+V_K)\log K},\qquad Y_K=K\delta_K.
\]
Then delta_K V_K -> 0, log(1/delta_K)=o(log K), Y_K/q_K -> infinity,
and log K/log(Y_K/q_K) -> 1.

Partition the moving interval into mesh intervals of length at most
delta_K in the normalized variable x=p/K. On each interval, dominate
the nonnegative profile in each residue class by its supremum and
apply (BT). Summing classes and intervals, the upper Darboux/BV
estimate gives
\[
\frac{M_K}{K^2}
\le (2+o(1))(I_K+\delta_KV_K)
=(2+o(1))I_K+o(1),
\tag{3.1}
\]
where M_K=sum_{Z_K<p<=K/5} c_K(p) log p.

This is an unconditional theorem under the stated profile hypotheses.
It does not prove RE-03 by itself: RE-04 must show how (3.1) enters
the same actual aggregate readout and defect used by the receiver.

## 4. Conditional proof

Assume RE-01 through RE-04 and the existing actual-zeta analytic,
positivity, finite determinant, and canonical-normalization providers.

1. RE-01 gives local Smith certificates for the actual weighted
   Bernoulli moment blocks.
2. RE-02 transfers those certificates to explicit bounds on the
   actual full harmonic-pencil coefficient costs c_K(p).
3. RE-04 supplies the actual profile dominating the moving-prime
   costs. The unconditional estimate (3.1) transports its mean bound
   to the moving-prime sum. The compatibility clause ensures that
   this cost is included in the same canonical small-factor readout.
4. RE-03 supplies the exact readout (1.3), its eventual multiplier
   and vanishing-error bounds (1.2), and the common cofinal defect
   bound (1.4), with w satisfying (1.1).
5. Apply the existing scalar theorem
   RecoveryRateBudget.cofinal_zeta7_cost_margin_of_recovery.
   Its hypotheses are precisely (1.1)--(1.4). It yields delta>0 and
   a cofinal set of positive indices with
   \[
   \log L_{\rm small}(K)
   \le\left(\frac{25493}{72000}-\delta\right)K^2.
   \]
6. Intersect this cofinal supply with the existing arbitrary-slack
   analytic estimate. CofinalLogMargin then gives c>0 and a cofinal
   sequence satisfying
   \[
   0<Q_K(\zeta(7))\le\exp(-cK^2),
   \qquad \deg Q_K\le K.
   \]
7. Apply the existing
   PolynomialBridge.irrational_of_cofinal_quadratic_decay.
   If zeta(7)=a/b with integers a and b>0, the integer-polynomial
   lattice receiver produces a positive integer tending to zero,
   a contradiction.

Therefore
\[
\boxed{
\mathrm{RE01}\land\mathrm{RE02}\land\mathrm{RE03}\land\mathrm{RE04}
\Longrightarrow
\zeta(7)\notin\mathbb Q.
}
\]

This is the assembled Strong Conditional Closure implication.

## 5. Scope and evidence boundary

The research assumptions concern weighted Bernoulli congruences,
transfer to the actual harmonic pencil, and cofinal recovery of the
actual primitive denominator. None asserts irrationality or the final
polynomial contraction.

The unconditional ingredients are the finite rational determinant
identities, canonical normalization, the existing positivity and
analytic providers (subject to their recorded evidence status), the
scalar recovery-margin theorem, the polynomial-lattice receiver, and
the Brun--Titchmarsh transport lemma.

No AHVRPNT or GRH assumption is needed in this particular route.

Important interface correction: the earlier illustrative split
(333/800)u+v<25493/72000 is not by itself the B11 interface. B11
requires the single exact readout (1.3), a vanishing error e_K, and
the common cofinal defect (1.4). A fixed moving-prime cost cannot be
put into e_K. It must be incorporated in the aggregate defect/readout
through RE-03 and RE-04. This assembly uses the exact B11 interface.

Repository inspection records B11 source preparation and dual
submission, but native execution and results remain UNKNOWN. The
first-layer Loewner/Hermite paper theorem does not yet prove RE-02 or
the cofinal budget. The second p-adic layer remains research work.

This file is a prepared paper proof assembly. It is not Lean-compiled,
does not promote any native evidence, and does not claim unconditional
irrationality. Lean execution requires a separate explicit assignment
of the exact source, package, target, and WSL-Leaner worker.
