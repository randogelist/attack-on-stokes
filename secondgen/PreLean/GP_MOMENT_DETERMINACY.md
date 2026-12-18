# GP moment determinacy and joint arithmetic-measure reconstruction

**Endpoint:** `GP_MOMENT_DETERMINACY`  
**Status:** complete on-paper proof, subject only to standard Carleman and Hausdorff moment-determinacy theorems; formal Lean adapter not yet written.  
**Signal:** !! — the canonical GP mixed moments determine the full two-variable measure, not merely its Gram kernel.

## 1. Canonical GP measure

Let
[
 \Omega=[0,1]\times[0,\infty),\qquad
 \mu_{GP}=\sum_{N\geq1}N^{-3}\,
 \delta_{(N^{-2},\log N)}.
]
Write (t) for the first coordinate and (x) for the second. Its mixed moments are
[
 M_{k,m}
 =\int t^kx^m\,d\mu_{GP}
 =\sum_{N\geq1}\frac{(\log N)^m}{N^{2k+3}}
 =(-1)^m\zeta^{(m)}(2k+3).
]
The total mass is (M_{0,0}=\zeta(3)).

## 2. Factorial upper bound for the even moments of the x-marginal

Let
[
 M_{2r}=\int x^{2r}\,d\mu_{GP}
 =\sum_{N\geq1}\frac{(\log N)^{2r}}{N^3}.
]
For (r\geq1), set (f_r(y)=y^{-3}(\log y)^{2r}) on (y\geq1).
It increases up to (y_0=e^{2r/3}) and decreases thereafter. Splitting the
integer sum at the two integers adjacent to (y_0), monotonicity gives
[
 \sum_{N\geq1}f_r(N)
 \leq \int_1^\infty f_r(y)\,dy
       +2\sup_{y\geq1}f_r(y).
]
The integral, with (u=\log y), is
[
 \int_1^\infty y^{-3}(\log y)^{2r}\,dy
 =\int_0^\infty u^{2r}e^{-2u}\,du
 =\frac{(2r)!}{2^{2r+1}}.
]
The maximum occurs at (u=2r/3), so
[
 \sup f_r
 =\left(\frac{2r}{3e}\right)^{2r}
 \leq\frac{(2r)!}{9^r},
]
using (n!\geq(n/e)^n). Therefore
[
 M_{2r}
 \leq (2r)!\left(\frac1{2^{2r+1}}+\frac2{9^r}\right)
 \leq (2r)!.
]
Since ((2r)!\leq(2r)^{2r}),
[
 M_{2r}^{-1/(2r)}\geq\frac1{2r}.
]
Hence
[
 \boxed{\sum_{r\geq1}M_{2r}^{-1/(2r)}=\infty.}
]
The x-marginal of (mu_{GP}) is therefore determinate by the Hamburger
Carleman criterion.

## 3. Every t-weighted x-marginal is also determinate

For each (k\geq0), define a positive measure on ([0,\infty)):
[
 \rho_k(B)=\int_{B\times[0,1]}t^k\,d\mu_{GP}(t,x).
]
Its even moments satisfy
[
 0\leq\int x^{2r}\,d\rho_k
 =\int t^kx^{2r}\,d\mu_{GP}
 \leq\int x^{2r}\,d\mu_{GP}=M_{2r},
]
because (0\leq t\leq1). Consequently
[
 \sum_{r\geq1}
 \left(\int x^{2r}\,d\rho_k\right)^{-1/(2r)}
 \geq
 \sum_{r\geq1}M_{2r}^{-1/(2r)}
 =\infty
]
whenever (ho_k) is nonzero. Thus each (ho_k) is determinate by
Carleman. The zero-measure case is trivially determinate.

## 4. Uniqueness of the full two-variable measure

Let (
u) be any finite positive Borel measure on
([0,1]\times[0,\infty)) with all mixed moments finite and satisfying
[
 \int t^kx^m\,d\nu
 =\int t^kx^m\,d\mu_{GP}
 \qquad\text{for all }k,m\geq0.
]
For each (k), define
[
 \rho_k^\nu(B)=\int_{B\times[0,1]}t^k\,d\nu.
]
The measures (ho_k^\nu) and (ho_k) have identical moments in (x).
Since (ho_k) is Carleman determinate, (ho_k^\nu=\rho_k) for every
(k).

In particular, for (k=0), the x-marginal of (
u) equals
[
 \rho_0=\sum_{N\geq1}N^{-3}\delta_{\log N}.
]
Thus (
u) is concentrated on the countable set of vertical fibres
(x=\log N). For each (N), define the conditional probability measure
(eta_N) on ([0,1]) by normalizing the restriction of (
u) to that
fibre. Its total mass is (N^{-3}).

Equality (ho_k^\nu=\rho_k), evaluated at the singleton
({\log N}), gives
[
 \int_0^1t^k\,d\eta_N(t)=N^{-2k}
 \qquad(k\geq0).
]
These are exactly the moments of the point mass
(delta_{N^{-2}}). The Hausdorff moment problem on the compact interval
([0,1]) is determinate, so
[
 \eta_N=\delta_{N^{-2}}.
]
This holds for every (N), and hence
[
 \boxed{\nu=\mu_{GP}.}
]

Therefore the complete mixed moment family
[
 \left\{(-1)^m\zeta^{(m)}(2k+3):k,m\geq0\right\}
]
uniquely determines the canonical GP measure among finite positive Borel
measures on ([0,1]\times[0,\infty)).

## 5. Consequence for P-coherence and AHVRPNT

This gives a precise reconstruction target:

Any positive spectral measure on ([0,1]\times[0,\infty)) whose mixed
moments agree with the GP zeta-derivative moments must equal (mu_{GP}).

Thus, if the AHVRPNT spectral construction can be represented by such a
positive measure and its moments are shown to equal the GP moments, measure
uniqueness supplies the measure-identification step of P-coherence.

It does **not** by itself prove:
- that the AHVRPNT averaging limit is represented by a positive measure on
  this exact domain;
- that its moments equal all GP mixed moments;
- that polynomial evaluation is transported by the spectral map;
- numerical algebraic independence of zeta values;
- global P-closure.

## 6. Lean formalization plan

1. Prove the unimodal sum-versus-integral estimate for (f_r).
2. Prove the factorial bound (M_{2r}\leq(2r)!).
3. Apply the imported Hamburger Carleman determinacy theorem to the
   x-marginal and each t-weighted x-marginal.
4. Use the Hausdorff moment determinacy theorem on ([0,1]) for each
   conditional fibre.
5. Assemble the joint-measure uniqueness theorem.

The source master register contains A34, a factorial-growth-to-Carleman
criterion, as a candidate supporting endpoint. Its exact source theorem and
`carlemanTerm` convention must be checked before using it. The derivation
above is self-contained at the mathematical level and does not rely on A34
as an axiom.

No Lean compilation, kernel verification, or worker submission is claimed.
