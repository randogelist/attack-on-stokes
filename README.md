# Attack on Stokes

**GGH · A Hilbert-geometric representation of Navier–Stokes regularity**

B-Tier theorem architecture — native realization in progress. Both terminal conjectures remain open.

<div align="center">

## $`\displaystyle\Large \boxed{C^\infty_{\sigma,0} \xrightarrow{\ \Gamma\ } \mathrm{GGH}_{\mathrm{rep}}^\infty \xrightarrow{\ \bar\pi\ } \mathrm{REGULAR}}`$

</div>

<p align="center">
  <img src="docs/main-theorem-tree.svg" alt="Dark GGH theorem tree with typeset formulas for M1–M11: common unforced structure, parallel open conjectures, separate forced extension and optional FK threshold." width="720">
</p>

<p align="center"><a href="docs/main-theorem-tree.svg">Full-size mathematical theorem tree (SVG)</a> · <a href="docs/UNFORCED.md">Unforced statements</a> · <a href="docs/FORCED.md">Forced and optional statements</a> · <a href="docs/FORMALIZATION.md">Formalization &amp; evidence</a></p>

## I. Unforced — GGH_MAIN

Let $S$ denote the smooth solenoidal data core (mean zero on the torus), $H_c$ the calibrated critical data Hilbert space, and $X_T$ the Stokes trajectory Hilbert space at fixed finite horizon $T$. Let $D_T^c\subset H_c$ be the ordinary NSE regularity domain through $T$, and $D_T=D_T^c\cap S$. The smooth-readout GGH quotient identifies admitted representatives exactly when they have the same initial readout.

The following are the six common structural theorem targets under native calibration, independent of the two terminal conjectures. They do not assert universal smooth-data admission.

### M1 · Surjective representation

<div align="center">

## $`\displaystyle\Large \boxed{\Gamma_T:S\twoheadrightarrow \mathrm{GGH}_{\mathrm{rep},T}^{\infty}}`$

</div>

The total map may retract nonadmitted inputs to a regular seed. Surjectivity onto the representative quotient is not full exact-datum coverage.

### M2 · Smooth readout fidelity

<div align="center">

## $`\displaystyle\Large \boxed{ \bar\pi:\mathrm{GGH}_{\mathrm{rep},T}^{\infty}\hookrightarrow S, \qquad \operatorname{im}\bar\pi=D_T }`$

</div>

<div align="center">

## $`\displaystyle\Large \bar\pi(\Gamma_T(a))=a\iff a\in D_T.`$

</div>

Fidelity holds on admitted data; the raw witness readout need not be injective.

### M3 · Ordinary NSE regularity

<div align="center">

## $`\displaystyle\Large \begin{gathered} F(u)=u-Q(u,u),\\ \gamma_T(a;v)=4\beta_v\|R_v(Ea-F(v))\|_{X_T},\\ \boxed{\gamma_T(a;v)<1\Longrightarrow \exists u\in X_T:\ F(u)=Ea.} \end{gathered}`$

</div>

The strict response gauge certifies an exact graph hit under the calibrated inverse and bilinear estimates. Native trace and solution adapters yield ordinary NSE regularity through $T$.

### M4 · Global Hilbert structure

<div align="center">

## $`\displaystyle\Large \boxed{ \mathrm{GGH}_{H,T}=X_T \cong_{\mathrm{isom.}}H_c\oplus Y_T }`$

</div>

The trace/forcing Stokes coordinates supply complete Hilbert geometry at fixed $T$. The nonlinear regular solution manifold need not itself be a Hilbert vector space.

### M5 · Local Fréchet–Lie structure

<div align="center">

## $`\displaystyle\Large \begin{gathered} [h,k]=(h\cdot\nabla)k-(k\cdot\nabla)h,\qquad J_a=DU_T(a)=R_{u_a}E,\\ \boxed{[J_ah,J_ak]_a=J_a[h,k]}. \end{gathered}`$

</div>

The smooth tangent fibre $\mathfrak g_a=J_a(S)$ inherits the Fréchet Lie algebra and the weak Hilbert metric through the native solution chart.

### M6 · Smooth–Hilbert density and null frontier

<div align="center">

## $`\displaystyle\Large \boxed{ \begin{aligned} \overline{X_T^\infty}^{\,X_T}&=X_T,\\ \overline{E(S)}^{\,X_T}&=E(H_c),\\ \overline{\mathfrak g_a}^{\,X_T}&=J_a(H_c),\\ \overline{D_T^c\cap S}^{\,D_T^c}&=D_T^c. \end{aligned}}`$

</div>

For the accessible radial interval endpoints $F_{\mathrm{acc}}$, the independent measure theorem gives, under admission openness,

<div align="center">

## $`\displaystyle\Large \boxed{\operatorname{Leb}_V(V\cap F_{\mathrm{acc}})=0 \qquad(0<\dim V<\infty,\ V\subset S).}`$

</div>

This does not establish density in all of $S$ or nullity of its entire nonadmitted remainder.

[Read the complete M1–M6 statements and analytic conditions →](docs/UNFORCED.md)

## Two terminal conjectures

<div align="center">

## $`\displaystyle\Large \boxed{\mathrm{GGH}_{C}\iff\neg\mathrm{GGH}_{O}}`$

</div>

Under the native calibration, small-data admission and openness, DU gives the logical duality. EH gives a necessary obstruction law. Neither branch is known to hold.

### M7 · GGH_C — Constructive conjecture

**OPEN**

<div align="center">

## $`\displaystyle\Large \boxed{\forall a\in S,\quad\bar\pi(\Gamma_T(a))=a}`$

</div>

Exact-data coverage for every required context and horizon. The preferred open differential estimate (AB63) is

<div align="center">

## $`\displaystyle\Large \frac{[-\langle\psi_a,[W,\mathcal A_a]\psi_a\rangle]_+} {\phi(q_W(a))}\le K(a),`$

</div>

with the fixed divergent Osgood primitive and a locally bounded ambient majorant $K$. AB64 is the corresponding conditional closure, not a proof of AB63.

### M8 · GGH_O — Ehrenfest obstruction

**OPEN**

<div align="center">

## $`\displaystyle\Large \boxed{F_{\mathrm{acc}}\ne\varnothing}`$

</div>

For an actual finite accessible endpoint, the calibrated obstruction law forces graph-norm escape and divergent oriented flux:

<div align="center">

## $`\displaystyle\Large \begin{gathered} \|u\|_{X_T}\to\infty,\qquad q_W\to0,\\ \boxed{\lim_{b\uparrow\tau_*} \int_{\tau_0}^{b} \frac{-\langle\psi,[W,\mathcal A]\psi\rangle} {\phi(q_W)}\,d\tau=+\infty.} \end{gathered}`$

</div>

Here $\tau$ is the log-amplitude parameter oriented toward the endpoint. The identity is a necessary consequence of an actual obstruction under the native hypotheses, not a constructed singularity.

[Read the duality, Ehrenfest identity and globalization conditions →](docs/UNFORCED.md#the-two-terminal-conjectures)

---

## II. Forced — FDSN

A separate package, not dependent on the truth of M7 or M8. Forced singularity is not an unforced counterexample.

### M9 · All-dimensional extension

For smooth solenoidal $h$ with zero initial trace, the force is changed by the exact quadratic expansion:

<div align="center">

## $`\displaystyle\Large \begin{aligned} u_h&=u+h,\qquad p_h=p,\\ f_h&=f+\partial_th-\nu\Delta h+(u\cdot\nabla)h +(h\cdot\nabla)u+(h\cdot\nabla)h. \end{aligned}`$

</div>

<div align="center">

## $`\displaystyle\Large \boxed{ (u_h(0),\mathcal N(u_h,p_h,f_h))= (u(0),\mathcal N(u,p,f)). }`$

</div>

Concrete smooth regular witnesses exist by manufacture on $\mathbb T^n$ and $\mathbb R^n$ for every finite $n\ge2$. The pinned 3D singular seeds provide the source-dependent periodic and cylindrical suspensions; pure finite-energy Euclidean singular lifts in $n>3$ remain open (TFRL_n).

### M10 · Analytical critical compensation

With the intrinsic positive rate $\rho$, accumulated action $A_s(t)=\int_s^t\rho(r)\,dr$, and $q_s(t)=e^{-A_s(t)}$,

<div align="center">

## $`\displaystyle\Large \boxed{q_s(t)+\int_s^t q_s(r)\rho(r)\,dr=1.}`$

</div>

<div align="center">

## $`\displaystyle\Large \boxed{\operatorname{Tr}\Pi_s([s,T_*))=1 \iff A_s(T_*^-)=+\infty.}`$

</div>

The terminal mass law is distinct from the sufficient closed forced regular-core admission condition

<div align="center">

## $`\displaystyle\Large \boxed{\frac{D(0)}{r^2}\le1.}`$

</div>

An actual singular witness requires the native continuation estimates and the source seed. The unity budget includes equality but is not a universal exact regularity threshold.

[Read the concrete forced witnesses, source scope and full energy laws →](docs/FORCED.md)

---

## III. Optional — arithmetic threshold

### M11 · FK critical threshold link

<div align="center">

## $`\displaystyle\Large \boxed{(R+1)\theta_R(p_R)=1 \iff (R+1)C_R=Z_R.}`$

</div>

For the wired finite FK model, $p_R\to p_c(d,q)$ under the stated sharpness, monotonicity and supercritical connectivity hypotheses. This is a structural unit-balance comparison, not a PDE–FK equivalence or a dependency of the other packages.

[Read the optional threshold statement →](docs/FORCED.md#iii-optional-arithmetic-threshold-bridge)

---

## Formalization status

| Recorded Netcup work pass | Compiled modules | Designated axiom audits | Additional compiled declarations |
| --- | :---: | :---: | :---: |
| [46620944769](https://github.com/randogelist/attack-on-stokes/actions/runs/46620944769) | 15 | 44 | 26 |

Evidence is bound to the exact historical source [bf74ecb…](https://github.com/randogelist/attack-on-stokes/tree/bf74ecb0636edbbbac47e8626a85629649b7c3ab). The 26 additional declarations were not separately designated for theorem-level audit. This is **NETCUP_WORK_PASS**, not native GGH closure or final theorem-binary certification.

**Active native construction:** WR05C — Stokes primitives, Hilbert completion and native trace (M4).

**Principal open coverage estimate:** AB63 — GGH_PRIME_OSGOOD_CONDITION (M7).

The public theorem order is not the implementation order. The native construction proceeds through M4 → M3 → M1 → M2 → M5 → M6.

## Repository map

| Location | Role |
| --- | --- |
| [docs/UNFORCED.md](docs/UNFORCED.md) | Detailed M1–M8, DU/EH and globalization |
| [docs/FORCED.md](docs/FORCED.md) | Detailed M9–M11, witnesses and energy identities |
| [docs/FORMALIZATION.md](docs/FORMALIZATION.md) | Work-pass chronology, construction order and source index |
| [PROJECT_GOAL.txt](PROJECT_GOAL.txt) | Registered macro goal |
| [endpoints/MAIN_FRONTIER.txt](endpoints/MAIN_FRONTIER.txt) · [JSON](endpoints/MAIN_FRONTIER.json) | Canonical public index and statement register |
| [endpoints/FORCED_FRONTIER.txt](endpoints/FORCED_FRONTIER.txt) | Canonical forced and optional register |
| [endpoints/STATE.json](endpoints/STATE.json) | Source-bound state and active obligations |
| [GGH.lean](GGH.lean) · [GGH_ENDPOINT.txt](GGH_ENDPOINT.txt) | Frozen native root and conditional Candidate 1 |
| [Spine/](Spine/) | Lean implementation and supporting conditional proofs |
| [evidence/](evidence/) · [Netcup setup](ci/netcup/README.md) | Retained evidence and authorized work-test infrastructure |

The canonical registers, implementation indices, project goal and source-bound evidence remain unchanged. Lean 4.33.0 and pinned Mathlib are retained on Netcup for authorized work tests. No provider pin has been adopted, production registration is unarmed, and native unconditional closure and final certification remain open.
