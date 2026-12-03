# `phaseSlice_helicalPower`

[Native declaration](../../LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/SchwartzPhase.lean#L275) · [Lean assembly](../CanonicalIdentities/PriorityIdentities/HelicalPower.lean)

## Two-field cross-spectrum

Let $T_p$ multiply the Fourier coefficients of two real fields $u,v$ by the same unit phase $p$. At each frequency $k$, choose two complex-linear maps $P_k,Q_k$ into the same complex inner-product space. The transformed fields satisfy

$$
\big\langle P_k\widehat{T_p u}(k),\ Q_k\widehat{T_p v}(k)\big\rangle
=
\big\langle P_k\widehat u(k),\ Q_k\widehat v(k)\big\rangle .
$$

Taking $v=u$ and $Q_k=P_k$ gives the projected power identity. For phases $a,b$ acting separately at a frequency, the cross-spectrum acquires the factor $\overline{a}b$. [Coefficient identity](../CanonicalIdentities/PriorityIdentities/PhasePower.lean)

- On the unit torus $\mathbb T^d$, the theorem applies to all smooth real velocity fields. Any lattice multiplier with $|p(k)|=1$ and $p(-k)=\overline{p(k)}$ reconstructs a smooth real field with the prescribed Fourier coefficients. It also preserves the class of divergence-free, mean-zero fields. [Periodic proof](../CanonicalIdentities/PriorityIdentities/PhasePowerPeriodic.lean)
- On $\mathbb R^d$, the theorem applies to real Schwartz fields with any number of components. An odd angle $\theta$ whose multiplier $p=e^{i\theta}$ has temperate growth reconstructs a real Schwartz field. Smooth compactly supported angles satisfy the growth hypothesis. [Euclidean proof](../CanonicalIdentities/PriorityIdentities/PhasePowerEuclidean.lean) · [Multiplier growth lemma](../CanonicalIdentities/PriorityIdentities/FourierPhasePower.lean)
- On $\mathbb R^3$, choosing the native helical projections gives the two-field identity for the project's `phaseSlice`. The two helical signs can be chosen independently. [Helical specialization](../CanonicalIdentities/PriorityIdentities/HelicalCrossSpectrum.lean)

Build the whole-space and helical modules with `lake build +PriorityIdentities.PhasePowerEuclidean +PriorityIdentities.HelicalCrossSpectrum` in `PriorityBase/CanonicalIdentities`. Build the torus module with `lake build PeriodicPhaseCrossSpectrum` in `LeanCutout/CompilePackets/Spine`.
