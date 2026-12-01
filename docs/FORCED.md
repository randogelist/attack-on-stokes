# GGH — Forced and optional theorem statements

[← Repository overview](../README.md) · [Unforced tree](UNFORCED.md) · [Forced & optional tree](FORCED.md) · [Formalization & evidence](FORMALIZATION.md)

## II. Forced Navier–Stokes

The forced package is separate from the unforced common tree and conjectures. Its exact graph action changes the force. Forced singularity is not an unforced counterexample.

### M9 — FDSN all-dimensional extension

**FDSN_ALL_DIMENSIONAL_EXTENSION**

For each finite $n\ge2$ and viscosity $\nu>0$, define the pressure-form graph residual

$$
\mathcal N(u,p,f)=\partial_tu-\nu\Delta u+(u\cdot\nabla)u+\nabla p-f.
$$

For smooth solenoidal $h$ with zero initial trace, set

$$
\begin{aligned}
u_h&=u+h,\qquad p_h=p,\\
f_h&=f+\partial_th-\nu\Delta h
 +(u\cdot\nabla)h+(h\cdot\nabla)u+(h\cdot\nabla)h.
\end{aligned}
$$

$$
\boxed{(u_h(0),\mathcal N(u_h,p_h,f_h))=
(u(0),\mathcal N(u,p,f))}
$$

The transformations satisfy $T_k\circ T_h=T_{h+k}$ and $T_h^{-1}=T_{-h}$; on compatible unrestricted pressure-fixed graph fibres they are free and transitive.

**Concrete regular witnesses.** Take a smooth time bump $\beta$ supported in $(0,s)$ and a nonconstant compact smooth spatial bump $\chi$ on $\mathbb R^n$.

| Domain | Velocity (zero initial datum, $p=0$) | Force |
| --- | --- | --- |
| $\mathbb T^n$, $n\ge2$ | $\beta(t)\sin(2\pi x_2)e_1$ | $(\beta'+4\pi^2\nu\beta)\sin(2\pi x_2)e_1$ |
| $\mathbb R^n$, $n\ge2$ | $\beta(t)(\partial_2\chi,-\partial_1\chi,0,\ldots,0)$ | $\partial_tu-\nu\Delta u+(u\cdot\nabla)u$ |

These are explicit smooth manufactured regular solutions, not singular witnesses.

**Source-dependent singular witnesses.** The pinned external 3D seed interface is [openai/NavierStokesAndEuler at f9e8bc5…](https://github.com/openai/NavierStokesAndEuler/tree/f9e8bc5b38b6e212696e8a30e3e91517af887bbd): [Euclidean theorem](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean), [periodic corollary](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean).

```mermaid
flowchart TD
    T["Pinned periodic 3D seed"] --> TN["T³ × Tⁿ⁻³ · n ≥ 3"]
    R["Pinned Euclidean 3D seed"] --> RT["R³ × Tᵐ · finite transverse volume"]
    R -.-> RN["Pure Rⁿ · n > 3<br/>TFRL_n OPEN"]
    TN --> P["Smooth prefix perturbation families"]
    RT --> P
    classDef open fill:#fff3cd,stroke:#b7791f,color:#663c00
    class RN open
```

The suspension is the exact identity

$$
u_n(t,x',y)=(u_3(t,x'),0,\ldots,0),\qquad
p_n=p_3,\qquad f_n=(f_3,0,\ldots,0).
$$

It preserves the equation and singular time $T_*=1$ within the pinned seed's hypotheses. Retain the Euclidean uniformly bounded kinetic-energy competitor qualification and the periodic smooth global competitor exclusion. Smooth solenoidal prefix perturbations supported before $s<1$ preserve the entire later tail and singular behavior.

The pure finite-energy Euclidean lift in $n>3$ remains open (TFRL_n); constant extension there has infinite energy and transverse cutoff creates additional residual terms. No 2D smooth-force singularity is asserted. The external seed declarations are source inputs, not independently audited upstream proofs in this repository.

### M10 — Forced analytical critical compensation

**FORCED_ANALYTICAL_CRITICAL_COMPENSATION**

On actual smooth forced NSE trajectories use the calibrated critical spaces $H=\dot H_\sigma^{n/2-1}$, $V=\dot H_\sigma^{n/2}$ and $V'=\dot H_\sigma^{n/2-2}$, with correct low-frequency conventions. Let $e=u/\|u\|_H$ at nonzero $u$, $J(u)v=-\nu Av-B(u,v)-B(v,u)$ and $\rho=(2\operatorname{Re}\langle J(u)e,e\rangle_H)_+$, using zero rate at $u=0$.

For restart $s$ put $A_s(t)=\int_s^t\rho(r)\,dr$, $q_s(t)=e^{-A_s(t)}$.

$$
\boxed{q_s(t)+\int_s^t q_s(r)\rho(r)\,dr=1}
$$

The positive trace-class-valued measure $d\Pi_s=q_s\rho\,|e\rangle\langle e|\,dt$ (zero projector at $u=0$) has terminal trace

$$
\boxed{\operatorname{Tr}\Pi_s([s,T_*))=1
\quad\Longleftrightarrow\quad A_s(T_*^-)=+\infty.}
$$

```mermaid
flowchart LR
    R["Intrinsic positive rate ρ"] --> A["Accumulated action A_s"]
    A --> Q["Remaining mass q_s = exp(−A_s)"]
    A --> M["Accumulated trace mass 1 − q_s"]
    Q --- U["Total mass = 1"]
    M --- U
```

Under the required native critical continuation estimates and forcing integrability, an actual finite singular endpoint forces infinite action. The trace identity alone does not produce a singular solution. Prefix perturbations leave the restarted tail measure invariant when the restart is after the perturbation.

**Distinct closed regular-core unity boundary.** Use the forced Stokes reference $U$ and the cutoff correction $w$. The source defines the normalized budget $D(0)/r^2$, with $\theta(\|w\|_H^2)=1$ inside the core. Under its critical energy and modified-flow continuation hypotheses,

$$
\boxed{\frac{D(0)}{r^2}\le1
\quad\Longrightarrow\quad D(t)\le r^2
\quad\Longrightarrow\quad
\text{exact forced NSE readout}.}
$$

Equality at one is included in this sufficient admission criterion. This budget is **not** the terminal mass-one law, nor an exact universal forced-regularity threshold. The [forced register](../endpoints/FORCED_FRONTIER.txt) retains the full energy identities, budget definition, source scopes and open formalization obligations.

---

## III. Optional arithmetic threshold bridge

### M11 — FK critical threshold

**PC_D_Q_CRITICAL_THRESHOLD_LINK**

For the finite wired random-cluster model, integer $d\ge2$, $q\ge1$, let $Z_R$ be the partition sum, $C_R$ the origin-to-boundary connectivity sum and $\theta_R=C_R/Z_R$. With $v=p/(1-p)$, the finite unit root satisfies

$$
\boxed{(R+1)\theta_R(p_R)=1
\quad\Longleftrightarrow\quad
(R+1)C_R=Z_R.}
$$

Under the stated FK sharpness, monotonicity and supercritical connectivity hypotheses, $p_R\to p_c(d,q)$. The link to GGH is a comparison of normalized positive-sum/Gram balance structures. No PDE–FK equivalence, shared dimension identification or closed universal numerical formula is asserted.

