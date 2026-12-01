# GGH — Unforced theorem statements

[← Repository overview](../README.md) · [Unforced tree](UNFORCED.md) · [Forced & optional tree](FORCED.md) · [Formalization & evidence](FORMALIZATION.md)

## I. Unforced Navier–Stokes

### Native setting

Fix viscosity $\nu>0$, finite physical horizon $T>0$, dimension $n\ge2$ and domain $\Omega=\mathbb T^n$ or $\mathbb R^n$. Use mean-zero smooth solenoidal data on the torus and the compatible smooth finite-energy Sobolev core on Euclidean space. Denote the smooth core by $S$, the calibrated critical data Hilbert space by $H_c$, and the Stokes trajectory Hilbert space by $X_T$.

$$
\begin{gathered}
S=C^\infty_{\sigma,0}(\mathbb T^n)
\quad\text{(periodic case)},\\
F(u)=u-Q(u,u),\qquad F(u)=Ea,\\
D_T^c=\{a\in H_c:\text{ordinary NSE regular through }T\},
\qquad D_T=D_T^c\cap S.
\end{gathered}
$$

Here $E$ is the heat lift and $Q$ is the calibrated symmetric bilinear Duhamel product. Let $W_T^\infty$ be the admitted representatives with smooth readout. Two representatives are identified exactly when they have the same initial readout:

$$
w\sim w' \iff \pi(w)=\pi(w'),\qquad
\mathrm{GGH}_{\mathrm{rep},T}^{\infty}=W_T^\infty/{\sim}.
$$

Distinguish the smooth-readout quotient from the ambient Hilbert space $\mathrm{GGH}_{H,T}=X_T$. The nonlinear solution manifold need not itself be a Hilbert vector space. The native constructions below are theorem targets under the specified analytic calibration; the common tree is not yet a completed native formal proof.

### M1 — Surjective representation

**GGH_SURJECTIVE_REPRESENTATION**

With representation soundness and completeness on the already regular domain, the induced readout identifies the quotient with $D_T$. A total surjection can be constructed by a regularity retraction $P_T:S\to D_T$ fixing $D_T$ and sending other inputs to a fixed regular seed (e.g. zero).

$$
\boxed{\Gamma_T=\bar\pi^{-1}\circ P_T:
S\twoheadrightarrow\mathrm{GGH}_{\mathrm{rep},T}^{\infty}}
$$

```mermaid
flowchart LR
    S["Smooth data S"] -->|"retraction P_T"| D["Admitted smooth data D_T"]
    D <-->|"bijective readout"| G["GGH smooth quotient"]
    S ==>|"surjection Γ_T"| G
```

This construction is set-theoretic, not an algorithm for deciding admission, not a continuous global selection, and not a surjection onto all rough vectors of $X_T$.

### M2 — Smooth readout fidelity

**GGH_SMOOTH_READOUT_FIDELITY**

$$
\boxed{
\bar\pi:\mathrm{GGH}_{\mathrm{rep},T}^{\infty}
\hookrightarrow S,\qquad
\operatorname{im}\bar\pi=D_T
}
$$

$$
\bar\pi\circ\Gamma_T=P_T,\qquad
\bar\pi(\Gamma_T(a))=a\ \Longleftrightarrow\ a\in D_T.
$$

On the admitted domain, the forward and reverse maps are mutually inverse. The raw witness readout can remain many-to-one; the trace of an arbitrary Hilbert trajectory need not be smooth.

### M3 — Ordinary NSE regularity readout

**GGH_REGULARITY_READOUT**

For a smooth reference $v$, let $b=\operatorname{tr}v$ and $a=b+\xi$. Use the actual linearized response $L_v$ and a calibrated bounded inverse (or the right inverse required by the soundness construction) $R_v$:

$$
\begin{aligned}
L_v h &= h-Q(v,h)-Q(h,v),\\
\|R_v Q(h,k)\|_{X_T}&\le\beta_v\|h\|_{X_T}\|k\|_{X_T},\\
\gamma_T(a;v)&=4\beta_v\|R_v(Ea-F(v))\|_{X_T}.
\end{aligned}
$$

$$
\boxed{\gamma_T(a;v)<1
\quad\Longrightarrow\quad
\exists u\in X_T:\ F(u)=Ea}
$$

After native calibration, the graph hit is an ordinary unforced NSE solution with the exact initial trace. Thus every admitted representative certifies regularity through $T$. Conversely, representation completeness requires approximate smooth references near already regular solutions and stability of their inverse responses. Together these give the readout equality $\bar\pi(\mathrm{GGH}_{\mathrm{rep},T}^{\infty})=D_T$.

Global readout requires compatible finite-horizon solutions, or an independently certified matching tail. A finite-horizon certificate is not a global regularity proof.

### M4 — Global Hilbert structure

**GGH_GLOBAL_HILBERT**

Realize the complete Stokes graph space in native trace and force coordinates. Write $Y_T$ for the calibrated Hilbert space of forcing coordinates and $A=-\mathbb P\Delta$ for the Stokes operator.

$$
\boxed{
\mathrm{GGH}_{H,T}=X_T
\ \cong_{\mathrm{isom.}}\
H_c\oplus Y_T
}
$$

The native Stokes coordinate map is

$$
u\longmapsto
(\operatorname{tr}u,\partial_tu+\nu Au).
$$

The heat lift $E$ is isometric with closed image, and $\operatorname{tr}E=I$. Finite orthogonal time cuts, causal propagation and local diagonal smallness are the route to $R_u=L_u^{-1}$ for every native $u\in X_T$. Uniform response bounds on bounded graph balls and exact midpoint identities support bounded-layer continuation.

```mermaid
flowchart LR
    A["Initial trace + Stokes forcing"] <-->|"isometry"| H["Complete X_T"]
    H --> K["Finite orthogonal time cuts"]
    K --> L["Diagonal smallness + causal advance"]
    L --> R["Bounded linearized inverse R_u"]
    R --> P["Native response charts"]
```

**Current native batch:** WR05C — Stokes primitives, Hilbert completion and native trace. Finite real spectral and causal-cut components already have recorded work-pass evidence; infinite-dimensional native realization remains open.

### M5 — Local Fréchet–Lie structure

**GGH_LOCAL_FRECHET_LIE**

The smooth solenoidal core $S$ has its compatible Sobolev projective-limit topology and the vector-field Lie bracket. At a regular datum $a$, use the compatible smooth solution chart $U_T$ and its differential $J_a=DU_T(a)=R_{u_a}E$ with $\operatorname{tr}J_a=I$.

$$
\begin{aligned}
[h,k]&=(h\cdot\nabla)k-(k\cdot\nabla)h,\\
\mathfrak g_a&=J_a(S),\\
\boxed{[J_a h,J_a k]_a=J_a[h,k]}&,\qquad
g_a(h,k)=\langle J_a h,J_a k\rangle_{X_T}.
\end{aligned}
$$

The bracket and Fréchet topology are transported to the smooth tangent fibre. The metric is a positive weak Hilbert metric. The claim is local and tangent-fibre based: it does not make the entire nonlinear regularity domain a Lie algebra or extend the bracket continuously to the full critical Hilbert completion without further estimates.

### M6 — Smooth–Hilbert density and null accessible frontier

**GGH_SMOOTH_HILBERT_DENSITY**

The compatible density statements are

$$
\boxed{
\begin{aligned}
\overline{X_T^\infty}^{\,X_T}&=X_T,\\
\overline{E(S)}^{\,X_T}&=E(H_c),\\
\overline{\mathfrak g_a}^{\,X_T}&=J_a(H_c),\\
\overline{D_T^c\cap S}^{\,D_T^c}&=D_T^c.
\end{aligned}}
$$

The first is smooth reference-path density; the second is heat-subspace density; the third is smooth tangent density in its closed Hilbert fibre; the fourth is relative density within the open admitted critical domain.

**M6.4–M6.7 — Independent accessible-frontier measure theorem.** For a smooth unit direction $\theta$ define

$$
U_\theta=\{\tau\in\mathbb R:e^\tau\theta\in D_T\},
\qquad
F_\theta=\{\text{finite endpoints of components of }U_\theta\}.
$$

```mermaid
flowchart LR
    A["Small-data interval"] --- B(("Endpoint"))
    B -.- C["Nonadmitted amplitudes"]
    C -.- D(("Endpoint"))
    D --- E["Another admitted interval"]
```

Schematic ray only: it does not assert that any finite endpoint exists. If $D_T$ is open, each $F_\theta$ is countable. Rational anchors, Borel endpoint graphs and log-polar integration then give

$$
\boxed{
\forall V\subset S,\ 0<\dim V<\infty:\qquad
\operatorname{Leb}_V(V\cap F_{\mathrm{acc}})=0
}
$$

where $V$ is a linear section and $F_{\mathrm{acc}}=\{e^\tau\theta:\tau\in F_\theta\}$. With calibrated bounded-layer continuation, an actual accessible endpoint additionally forces graph-norm escape.

The measure theorem is independent of the coverage conjectures. It does **not** show density of regular data in all of $S$, or nullity of the entire nonadmitted remainder. Its abstract proof route is mathematically A-Tierable in intent; exact formal interfaces are pending.

---

### The two terminal conjectures

DU (constructive–obstructive duality) and EH (Ehrenfest obstruction necessity) are shared theorem support, independent of the common M1–M6 tree. In a calibrated context with open admission and a small-data core,

$$
D_T=S\quad\Longleftrightarrow\quad F_{\mathrm{acc}}=\varnothing.
$$

Across all required contexts and horizons:

$$
\boxed{\mathrm{GGH_C}\quad\Longleftrightarrow\quad
\neg\mathrm{GGH_O}}
$$

Neither branch has been proved.

#### M7 — GGH_C: constructive exact-data admission (OPEN)

$$
\boxed{\forall a\in S,\quad\bar\pi(\Gamma_T(a))=a}
$$

Equivalently, every smooth initial datum is admitted exactly, not merely mapped to a fallback regular representative. Quantify all required contexts and horizons. The preferred differential route is AB63 (**GGH_PRIME_OSGOOD_CONDITION**), with conditional closure AB64.

Along an existing admitted ray $a_\tau=e^\tau\theta$, let $\psi=u/\|u\|_{X_T}$ and $G=R_uQ(u,-)$. For the real Hilbert inner product set

$$
S_G=\tfrac12(G+G^*),\qquad A_G=\tfrac12(G-G^*),\qquad
\mathcal A=A_G+[S_G,P_\psi].
$$

Then $\mathcal A^*=-\mathcal A$, $\psi'=\mathcal A\psi$. With the positive Fourier observable $W$ from AB59, $q_W=\langle\psi,W\psi\rangle$ and the fixed Osgood weight $\phi$ satisfying $\int_0^1 ds/\phi(s)=\infty$,

$$
\frac{d}{d\tau}q_W=\langle\psi,[W,\mathcal A]\psi\rangle.
$$

The proposed bound is

$$
\boxed{
\frac{[-\langle\psi_a,[W,\mathcal A_a]\psi_a\rangle]_+}
{\phi(q_W(a))}\le K(a)
}
$$

on already admitted nonzero smooth data, for a majorant $K$ locally bounded on the entire nonzero ambient smooth space, including potential nonadmitted points. This is the open estimate, not a proved uniform bound.

#### M8 — GGH_O: Ehrenfest obstruction (OPEN)

There exists an actual accessible radial endpoint in at least one required calibrated context:

$$
\boxed{F_{\mathrm{acc}}\ne\varnothing.}
$$

At any such finite endpoint, orient $\tau$ toward the endpoint $\tau_*$, reversing the generator sign for a left endpoint. EH gives the necessary behavior

$$
\begin{gathered}
\|u\|_{X_T}\longrightarrow\infty,\qquad q_W\longrightarrow0,\\
\boxed{
\lim_{b\uparrow\tau_*}
\int_{\tau_0}^{b}
\frac{-\langle\psi,[W,\mathcal A]\psi\rangle}{\phi(q_W)}\,d\tau
=+\infty .
}
\end{gathered}
$$

The displayed orientation parametrizes the approach from below; the positive-part charge also diverges. This is a necessary obstruction law under native calibration, not evidence that an obstruction actually exists. Failure to establish AB63 does not construct an obstruction. The parameter $\tau$ here is log-amplitude, not physical time.

The corresponding total regularity retraction satisfies the abstract equivalence

$$
P_T\ \text{injective}\quad\Longleftrightarrow\quad
D_T=S\quad\Longleftrightarrow\quad P_T=I_S.
$$

The native construction and global injectivity are open. Raw witness readout injectivity is not required.

**Globalization.** In the selected periodic 3D convention the QFB horizon is $T_Q(a,\nu)=\|a\|_2^4/(4\pi^2\nu^5)$. Use a fixed target horizon only with an independently established matching tail and overlap. Otherwise work on every finite horizon and glue by native uniqueness. No arbitrary-dimensional extrapolation of QFB is assumed.

