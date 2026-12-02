# Dimensional endpoints for the two checkpoints

Each endpoint is a proposed statement for a context $c=(d,\Omega,\nu)$, where $d\ge2$ is a finite integer, $\Omega$ is the unit flat torus $\mathbb T^d$ or the whole space $\mathbb R^d$, and $\nu>0$. Add $0<T<\infty$ when an endpoint uses a fixed physical horizon. An estimate may depend on $d$, the domain, and the Fourier convention. Uniform constants across dimensions require their own estimates.

The [coverage register](CHECKPOINT_DIMENSIONAL_ENDPOINTS.json) assigns every checkpoint to both domains in dimensions $2$, $3$, $4$ and the family $d\ge5$. Its 64 entries after expansion describe where a construction must work. Proof status and the number of open bridges come from the [checkpoint tracker](../README.md#checkpoint_major). The [subbridge graph](DIMENSIONAL_BRIDGE_GRAPH.md) supplies the dependency order.

## Shared inputs for assembly

| Input | Convention carried into an endpoint |
| --- | --- |
| Frequency and regularity | Use $\lambda(\xi)=4\pi^2\lvert\xi\rvert^2$, nonzero lattice modes on the mean-zero torus, and Lebesgue measure on $\mathbb R^d$. Use the physical derivative weight $\sqrt\lambda$ for homogeneous Sobolev norms. The critical **data** order is $s_d=d/2-1$. The Fourierman **trajectory** order is $s_d+1/2$. |
| Initial data | QFB accepts solenoidal energy data. GGH uses the real solenoidal smooth Sobolev core, $C^\infty_{\sigma,0}$ on the torus and $H^\infty_\sigma=\bigcap_{m\ge0}H^m_\sigma$ on the whole space. Domain equivalence uses the source’s solenoidal Schwartz data on $\mathbb R^d$. Measureman below proposes its Gaussian on that Schwartz space. An application on a larger class needs a theorem at that scope. |
| Physical solution | Carry the equation and force, viscosity, initial trace, physical interval, velocity representative, and pressure gauge. For a finite-horizon GGH argument use the graph on that interval. For continuation use the actual maximal physical solution. For a weak tail specify which Leray–Hopf path agrees with the prefix. |

A restriction from a longer horizon must recover the previous trajectory. A change of domain or dimension must carry the hypotheses used by the receiving edge. In particular, changing the Fourier measure, critical exponent or energy class can change admissibility. [Native smooth data](subspines/M5.1.md) · [Local cutout endpoints by subbridge](SUBSPINE_CUTOUT_ENDPOINTS.md)

## Forced FDSN

**M9.** On a physical time interval with initial trace, take an admissible smooth solenoidal velocity $u$, pressure $p$ in the chosen gauge and force $f$. Write $L_\nu(u,p)=\partial_tu-\nu\Delta u+(u\cdot\nabla)u+\nabla p$ and $\Sigma(u,p,f)=(u(0),L_\nu(u,p)-f)$. For a smooth solenoidal $h$ with $h(0)=0$, keep the pressure and put

$$
T_h(u,p,f)=\bigl(u+h,p,\,
 f+\partial_th-\nu\Delta h+(u\cdot\nabla)h+(h\cdot\nabla)u+(h\cdot\nabla)h\bigr).
$$

Expansion gives $\Sigma T_h=\Sigma$ and $T_kT_h=T_{h+k}$. At fixed pressure, two triples in one unrestricted smooth fibre determine the unique shift $h=u_2-u_1$. For a force class with energy or support restrictions, check that the transformed triple belongs to that class. A smooth perturbation supported strictly before a seed’s terminal time preserves its later velocity, pressure and force. Distinct prefix perturbations give distinct velocities with a common tail. Distinct forces require uniqueness for the corresponding fixed-force smooth problem. A singular-family conclusion additionally carries the seed’s admissibility and its exclusion of competitors in the target class.

Both domains admit manufactured smooth witnesses for every $d\ge2$. For a compact transverse torus, $Iu(x,y)=(u(x),0)$ commutes with the physical residual and $\|Iu\|_2^2=\operatorname{vol}(\mathbb T^m)\|u\|_2^2$. This provides periodic suspensions from a three-dimensional seed. The cylinder $\mathbb R^3\times\mathbb T^m$ still needs its full-class comparison theorem. On pure $\mathbb R^{3+m}$ a nonzero constant lift has infinite kinetic energy. The finite-energy correction and terminal competitor exclusion are M9.8. The two-dimensional contract covers the graph action and regular witnesses. [Forced frontier](FORCED_FRONTIER.txt) · [Cylinder comparison](subspines/M9.6.md) · [Euclidean correction](subspines/M9.8.md)

## Unforced GGH

**M1–M6.** For each finite horizon take $s_d=d/2-1$, the native smooth solenoidal data space $S_c$ and the calibrated Sobolev scale $H_c^s$. The linear Stokes statement permits **every real Sobolev order**. Its specialization at $s_d$ is a surjective isometry from the complete Stokes graph $X_{c,T}$ to its weighted trace and forcing coordinates

$$
u\longmapsto (u(0),\,\partial_tu+\nu Au)
 \in H_c^{s_d}\oplus L^2(0,T;H_c^{s_d-1}),\qquad A=-\mathbb P\Delta .
$$

The graph metric weights the squared forcing norm by $\nu^{-1}$. The torus can use a homogeneous mean-zero metric calibrated to the source radius. The whole-space construction retains inhomogeneous low frequencies. Compact suspension into $d+m$ raises the critical exponent by $m/2$, so transport of a GGH certificate requires a target norm estimate and response control for target perturbations.

For the heat lift $E$ and signed quadratic Duhamel map $Q$, the native identification must give $u-Q(u,u)=Ea$ exactly on ordinary projected trajectories with trace $a$, including pressure recovery in the native gauge. The smooth-readout witness quotient then maps bijectively to the smooth admitted regular domain $D_{c,T}$. Given a regular seed, one obtains the total M1 surjection from $S_c$ by sending data outside $D_{c,T}$ to the seed representative. Exact readout for every input is the extra M7 assertion. The packet also requires bounded-layer response, a Lie bracket on the smooth tangent space, and density inside the relevant heat, tangent and admitted solution spaces. Its separate M6 nullity statement concerns accessible radial endpoints on finite-dimensional sections. [Stokes assembly](M4_1_DIMENSIONAL_ASSEMBLY.md) · [Native response](M4_2_NATIVE_RESPONSE_B_TIER.md) · [Exact graph readout](subspines/M3.1.md)

## Ehrenfest obstruction

**EH and M8.** At fixed physical $T$, vary the datum $e^\tau\theta$ along an admitted interval. For the corresponding trajectory $u(\tau)$, set $\psi=u/\|u\|_X$ and $q_W=\langle\psi,W\psi\rangle$ with the calibrated positive injective weight. At an actual finite accessible radial endpoint, bounded-layer continuation and the bounds $0<c_0\le\langle u,Wu\rangle\le C_0$ near a nonzero strong-$L^2$ endpoint yield $\|u\|_X\to\infty$ and $q_W\to0$. For the prescribed weight $\phi$ with divergent Osgood primitive at zero, the oriented proper integral of $-dq_W/\phi(q_W)$ tends to $+\infty$. Orientation is toward the endpoint, including a left endpoint. This law ranges over both domains in every dimension. M8 asks for existence of one such endpoint in at least one required context and horizon. [Weighted-energy hypotheses](subspines/EH03.md) · [Oriented flux](subspines/EH04.md)

## Constructive conjecture

**M7.** For every $c,T$ and every $a\in S_c$, seek an actual unforced witness with readout exactly $a$, equivalently $D_{c,T}=S_c$. Assemble a global trajectory using restrictions of the same solution, or compatible solutions on cofinal horizons with uniqueness on overlaps. A regular prefix and a proven tail can serve where their trace and physical trajectory match. Openness and an admitted small-data neighborhood give the registered duality. A missing datum yields a first accessible radial endpoint, and an accessible endpoint lies outside $D_{c,T}$. Under these hypotheses M8 is the negation of M7. [Horizon assembly](subspines/M3.2.md) · [Duality](subspines/DU02.md)

## QFB

For every finite $d\ge2$, $\Omega\in\{\mathbb T^d,\mathbb R^d\}$, $\nu>0$, and solenoidal energy datum $a$ (mean zero on the torus), seek an explicit finite $\tau_{d,\Omega}(\nu,a)$. Construct a Leray–Hopf path from $a$. The same cutoff must serve **every** such path. For each $\delta>\tau_{d,\Omega}$, the path has a smooth representative on $[\delta,\infty)$, satisfies energy equality from $\delta$, and its shift is the unique Leray–Hopf velocity from its restart trace.

The unit-three-torus source gives $\tau_Q=\|a\|_2^4/(8\pi^2\nu^5)$, a closed smooth tail from $2\tau_Q$, and all three restart conclusions for every $\delta>\tau_Q$. The zero datum has the zero solution. [Periodic QFB dossier](subspines/D3-QFB.md)

| Dimension | Route to a regular restart |
| --- | --- |
| $d=2$ | Use the two-dimensional energy-space regularity and uniqueness theorem on each domain with cutoff zero. For rough data the restart time is strictly positive. |
| $d=3,4$ | A domain-calibrated critical small-data estimate yields the sufficient cutoff below. Euclidean regularity-time estimates of the respective orders $\nu^{-5}\|a\|_2^4$ and $\nu^{-3}\|a\|_2^2$ are available. [Braz e Silva, J. P. Zingano and P. R. Zingano](https://arxiv.org/abs/1706.10173) |
| $d>4$ | Energy and one gradient leave the critical high frequencies uncontrolled. Supply a separate tail estimate for every admissible weak path. |

For $d=3,4$, set $\theta=d/2-1$, $E=\|a\|_2^2$. Assume a good Leray–Hopf trace with $\|u(s)\|_{\dot H^\theta}<\varepsilon_{d,\Omega}\nu$ starts a global solution, smooth for positive elapsed time and unique against Leray–Hopf competitors. A sufficient cutoff is
$$
\tau_{\rm adm}=\frac{1}{2\nu}
\left(\frac{\sqrt E}{\varepsilon_{d,\Omega}\nu}\right)^{2/\theta}.
$$
Choose $\tau_{\rm adm}<t<\delta$. Dissipation supplies a good $s<t$ with $\|\nabla u(s)\|_2^2\le E/(2\nu t)$. Homogeneous spectral interpolation gives $\|u(s)\|_{\dot H^\theta}\le\sqrt E(2\nu t)^{-\theta/2}<\varepsilon_{d,\Omega}\nu$. Continue the same path from $s$. At $\delta$ it is already smooth, so classical energy equality and weak–strong uniqueness give the required restart conclusions.

For $\theta>1$ and a spectral cutoff $K>0$, the low-frequency contribution to the time-averaged squared critical norm on $(0,t)$ is at most $K^{2(\theta-1)}E/(2\nu t)$. A bound on the complementary average $t^{-1}\int_0^t\|P_{>K}u\|_{\dot H^\theta}^2\,ds$ bringing their sum below $(\varepsilon_{d,\Omega}\nu)^2$ would supply the missing small trace. Deriving it from the stated data is open on this route. Global smoothness from time zero additionally requires a compatible regular prefix on the same trajectory.

## Domain equivalence

**D1-TRANSFER.** Fix the same finite $d\ge2$ and $\nu>0$ on both domains. Let $A_{d,\nu}$ assert global ordinary regularity for every solenoidal Schwartz datum on $\mathbb R^d$, and $B_{d,\nu}$ for every smooth, mean-zero, solenoidal datum on $\mathbb T^d$. Use the native velocity, pressure and energy contracts on each side. In particular, the whole-space evolution has a uniform energy bound and Sobolev bounds on compact time windows. An extension of $A_{d,\nu}$ to the larger $H^\infty_\sigma$ data space requires a data-class comparison. [Whole-space datum and evolution](../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Euclidean.lean#L77) · [Periodic admissible datum](../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Periodic.lean#L29)

For each domain $\Omega$, let $O_\Omega(d,\nu)$ assert that some admissible datum has a physical maximal front with finite positive lifetime. Supply a maximal front for every native datum. The two local lifetime theorems identify regularity of that datum with infinite lifetime. Taking the negation of the universal quantifier gives $\neg A_{d,\nu}\iff O_{\mathbb R^d}(d,\nu)$ and $\neg B_{d,\nu}\iff O_{\mathbb T^d}(d,\nu)$. [Whole-space lifetime theorem](../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Euclidean.lean#L112) · [Periodic lifetime theorem](../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Periodic.lean#L65)

| Physical transfer to establish at the same $d,\nu$ | Consequence |
| --- | --- |
| A Euclidean finite-lifetime witness implies existence of a periodic finite-lifetime witness. | $B_{d,\nu}\Rightarrow A_{d,\nu}$ |
| A periodic finite-lifetime witness implies existence of a Euclidean finite-lifetime witness. | $A_{d,\nu}\Rightarrow B_{d,\nu}$ |

The two implications assemble to $A_{d,\nu}\iff B_{d,\nu}$. Each asks for existence of a target witness. Its datum and lifetime may depend on the source witness. In a dimension where both native universal regularity theorems are independently available, their conjunction also gives the equivalence. With a native periodic Galerkin package and a whole-space Friedrichs package for every datum, the all-dimensional cutout additionally identifies this equivalence with equivalence of the two universal Fourier tests. The three-dimensional cutout supplies a specialization with periodic $H^1$ escape and failure of the endpoint Fourier budget. Constructing the transfers in general dimensions remains open. [All-dimensional Fourier reduction](../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/AllDimensions.lean#L49) · [Three-dimensional physical reduction](../LeanCutout/Library/NSEABReduction/file_0000000039f88210bb5e4ca0cb74beba-v1/NSEABReduction.lean#L98) · [D1 dossier](subspines/D1-TRANSFER.md)

## Weak Fourierman

**Proposed endpoint.** Fix the unforced context, smooth admissible datum $a$, and its maximal physical velocity and pressure $(u,p)$ with lifetime $T_*>0$. Let $\tau_Q=\tau_Q(d,\Omega,\nu,a)<\infty$ be a cutoff supplied by the QFB endpoint on the same domain and put $L=\min(T_*,\tau_Q)$. On the unit torus use counting measure on $\mathbb Z^d\setminus\{0\}$. On the whole space use Lebesgue measure on $\mathbb R^d$. Denote this measure by $\rho_\Omega$ and use the Fourier phase $e^{-2\pi i x\cdot\xi}$. Set

$$
Q_{d,\Omega}(t)=\int |\xi|^{d-1}|\widehat u(t,\xi)|^2\,d\rho_\Omega(\xi),
\qquad
B_{d,\Omega}(L)=\int_0^L Q_{d,\Omega}(t)^2\,dt .
$$

On $\mathbb R^d$, the physical scaling $u_b(t,x)=b\,u(b^2t,bx)$ gives $Q_{u_b}(t)=b\,Q_u(b^2t)$. Consequently $B_{u_b}(L/b^2)=B_u(L)$. On the unit torus the same spatial order follows from the native Sobolev embedding. Both integrals are nonnegative extended integrals. The goal is $B_{d,\Omega}(L)<\infty\Rightarrow T_*=\infty$, with a global ordinary smooth pair agreeing with the original velocity and pressure on its entire front, in the chosen pressure gauge. At $d=3$ the unit-torus weight is exactly $|k|^2$, and the source cutoff is $\|a\|_2^4/(8\pi^2\nu^5)$. [Periodic theorem](../LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/WeakFouriermanB.lean#L53) · [Definition of the budget](../LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/FourierBudget.lean#L26)

**B-Tier implication.** With $s=(d-1)/2$, the budget controls $L^4(0,L;\dot H^s)$. The domain's homogeneous Sobolev inequality gives $L^4(0,L;L^{2d})$, since $1/(2d)=1/2-s/d$. The equality $2/4+d/(2d)=1$ makes this a Serrin continuation pair. If $T_*\le\tau_Q$, the finite budget controls the full interval up to $T_*$, and native continuation contradicts maximality. This also covers $T_*=\tau_Q$. Thus $T_*>\tau_Q$. Choose $\tau_Q<\delta<\eta<T_*$, identify the regular tail of the same Leray–Hopf trajectory with $u$ on their overlap, match the pressure gauges and glue the smooth pairs. This also permits a strictly positive restart when $\tau_Q=0$. [Dimensional tail contract](subspines/D3-QFB.md) · [Periodic Serrin criterion, Theorem 1.3](https://arxiv.org/pdf/2009.06596#page=3)

**Bridge obligations.** `WEAK-FOURIERMAN-TORUS` realizes the lattice sum, exact three-dimensional specialization, physical continuation and periodic pressure normalization. `WEAK-FOURIERMAN-EUCLID` realizes the continuous-frequency norm, its low-frequency interpretation on finite-energy data, physical continuation and a whole-space pressure gauge. Both consume `D3-QFB` for their own domain's finite cutoff and same-path tail. The budget remains an explicit premise on the given trajectory.

## Measureman

Fix a finite integer $d\ge2$ and $\nu>0$. On the torus take $X_\Omega=C^\infty_{\sigma,0}(\mathbb T^d)$. For the whole-space proposal take $X_\Omega=\mathcal S_\sigma(\mathbb R^d)$ with its Schwartz topology. Fix a centered, nondegenerate, full-support reference Gaussian $\gamma_\Omega$ on this space before varying $R$. On $\mathbb T^3$ start from the historical reference Gaussian for `measureman_B` and modify only finitely many variances by positive factors for each $R$. Write $\operatorname{Reg}_\nu(a)$ for global smooth ordinary unforced regularity. The proposed dimensional size index $s_d=d/2-1$ recovers the historical $\dot H^{1/2}$ condition at $d=3$. Seek centered, full-support Gaussian probabilities $\mu_{\nu,R}\sim\gamma_\Omega$, $R>1$, satisfying
$$
  \lim_{R\to\infty}\mu_{\nu,R}(E_{\nu,R})=1,\qquad
  E_{\nu,R}=\{a:\operatorname{Reg}_\nu(a),\quad
                \|a\|_2^2>R,\ \|a\|_{\dot H^{s_d}}>R\}.
$$
The measures vary with $R$. Equivalence preserves which sets have probability zero, while the mass assigned to this varying event can change. At $d=2$ the critical norm is the $L^2$ norm, so both inequalities remain consistent. Each domain bridge must supply measurability of this joint event.

**Finite-coordinate reduction.** Write the reference as the law of a convergent independent Gaussian series in $X_\Omega$. For each $R$, suppose one nonzero coordinate direction $h$ and parameters $0<A<B,\ \sigma>0$ satisfy two conditions. First, the two compact segments $\{th:A\le |t|\le B\}$ lie in the interior of $E_{\nu,R}$, including both signs. Second, $\Pr(A\le|\sigma g|\le B)>1-\varepsilon_R$ for a standard normal $g$, where $\varepsilon_R\to0$. Compactness gives a single zero-neighborhood $V$ that can be added to those segments while staying in the event. Choose a smaller neighborhood $W$ with $W+W\subset V$. Series convergence puts the unchanged tail in $W$ with probability above $1-\varepsilon_R$ after a sufficiently long truncation. Give the selected coordinate amplitude $\sigma g$ and shrink the remaining finitely many variances, keeping them positive, until their sum also lies in $W$ with that probability. The union bound gives $\mu_{\nu,R}(E_{\nu,R})\ge1-3\varepsilon_R$. The changed finite-dimensional Gaussian laws have positive densities, so the resulting measure remains equivalent to $\gamma_\Omega$.

**Domain realizations.** The periodic shear $e_2\sin(2\pi K x_1)$ evolves by heat for every amplitude. In $\mathbb R^d$, a real finite-energy candidate uses smooth Fourier bumps near $\pm K e_1$ projected onto transverse directions. For bumps with fixed width and unit $L^2$ norm, the critical norm is comparable to $K^{s_d}$ and the Fourier $L^1$ norm weighted by $|\xi|^{-1}$ is $O(K^{-1})$. These estimates give room for large amplitudes. The packets still require a native regularity neighborhood. A small Fourier $\mathcal X^{-1}$ norm is one possible way to establish that neighborhood while retaining both large-data bounds. Each bridge must realize its packet coordinates in the chosen reference Gaussian and prove the required neighborhood in its stated topology.

## Matching the endpoints

| Reused output | What the next edge still needs |
| --- | --- |
| GGH at a finite horizon → EH/M8 or M7 | Use the same admitted domain and physical readout. EH gives a law at each actual boundary endpoint. M8 requires one such witness. M7 requires a representative for every datum and compatible restrictions to pass to all time. |
| Native maximal front → D1 or Fourierman | D1 uses existence of an obstruction in the other domain at the same $d,\nu$. Fourierman follows one fixed trajectory in the original domain up to its own maximal time. |
| QFB → Fourierman | Supply that datum’s finite cutoff, a Leray–Hopf path from it, weak–strong agreement up to the overlap and compatible pressure recovery there. In $d\ge5$ both Fourierman branches inherit the open QFB input. |
| Regular trajectories → Measureman | A full-support varying Gaussian limit requires neighborhoods of regular data with both size bounds in the stated topology. One large regular trajectory alone supplies no probability estimate. |
| Forced FDSN → a higher-dimensional forced family | Match the target residual, allowed forces, finite-energy class and comparison class. An unforced application additionally needs an independent argument that the force vanishes on the required interval and the trace gives the required unforced evolution. |
