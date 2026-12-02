# WR05C-L1 · Weighted real solenoidal Fourier spaces

**B-Tier status.** Derived on the registered inputs.

**Target.** Construct the real Hilbert scale in Fourier coordinates for physical multiplier λ=4π²|ξ|², with bounded real and transverse constraints and compatible cutoffs.

**Hypotheses.** Use a symmetric frequency measure and even scalar weight m=δ+λ bounded below on retained frequencies. Count nonzero lattice modes on the unit torus and use Lebesgue measure on Euclidean space.

$$
H^r_\sigma\simeq\{c\in L^2(m^r\,d\mu;\mathbb C^d):c(-\xi)=\overline{c(\xi)},\ \xi\cdot c(\xi)=0\},\qquad P_Rc\longrightarrow c.
$$

### S1

**The physical Fourier scale is a real Hilbert space at each real order r.**

Put λ=4π²|ξ|², m=1+λ, or m=λ on the nonzero unit-torus lattice. Multiplication by m^(r/2) is unitary from weighted coefficient L² onto unweighted L², with inverse m^(−r/2). Use counting measure on the lattice and Lebesgue measure on ℝⁿ.

### S2

**Reality, solenoidality and their spectral truncations are closed constraints.**

Conjugate reflection Jc(ξ)=conj(c(−ξ)) is a real-linear isometric involution. P(ξ)=I−ξ⊗ξ/|ξ|² is an even real orthogonal projection away from zero. Set P(0)=I in ℝⁿ and delete the torus zero mode. The commuting bounded maps (I+J)/2 and P project onto the common fixed space and commute with every even scalar cutoff.

Uses [S1](#s1).

### S3

**These coefficients realize the physical divergence-free distributions, including at negative r.**

Polynomial growth of m^(−r/2) bounds the action on Schwartz tests by weighted Cauchy–Schwarz. With phase exp(2πix·ξ), distributional divergence transforms to 2πiξ·c. Local integrability gives its vanishing exactly when ξ·c=0 a.e. Using weighted Plancherel, changing the weight to 1+|ξ|² changes either comparison constant by at most (2π)^|r|.

Uses [S2](#s2).

### S4

**Symmetric spectral cutoffs converge in each physical Sobolev norm.**

For $c$ in the order-$r$ space let $P_R c=\mathbf{1}_{\lambda\le R}c$. The squared error is $\int_{\lambda>R}m^r|c|^2\,d\mu\to0$ by integrability. Evenness preserves the two constraints from S2. This applies to counting and Lebesgue frequency measures, including negative $r$.

Uses [S2](#s2).

**Scope of the conclusion.** The Euclidean scale here is inhomogeneous. Removing the single null frequency does not create a spectral gap. Statements of norm equality use the physical weight on both sides.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_1/WR05C-L1.txt) · [criticalSobolevRepr](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpaces.lean#L194) · [norm_fourier_eq](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L89)
