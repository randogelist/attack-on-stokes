# SM-T08 · Positive transfer above viscous dissipation

For the registered Fourier Gaussian, SM-T08 follows if arbitrarily late spherical cutoffs have small probability of accumulating a large **positive transfer above viscous dissipation during high-enstrophy times**. The moderate-enstrophy part has a deterministic bound from energy alone. The concentration estimate on the remaining times is open.

## Pathwise comparison on the original window

Fix viscosity ν > 0 and a lattice radius m ≥ 1 independent of the cutoff. At cutoff n+1 use the actual Galerkin solution u from the projection of the sampled datum a. All integrals are over the original window [0,H], where H = ‖a‖₂⁴/(8π²ν⁵). Write w = P_{>m}u, E = ‖a‖₂², D = ‖∇u‖₂², Y = ‖Λ^{1/2}u‖₂² and Z = ‖Λ^{3/2}u‖₂². The action is B = ν⁻³∫D². Write d for the smaller of the two squared Ḣ^{3/2} helicity norms of w. Orthogonality gives 2d ≤ Z. The constants C, L_m and G = ‖a‖²_{Ḣ^{1/2}} + 2L_m(a) are those in [Critical transfer, §§1–4](T3_CriticalTransfer.txt).

Use the signed power T(w) = −⟨(w·∇)w,Λw⟩ and define two nonnegative rates

    p = max(2T(w) − νZ, 0),          s = max(4CD√d − νZ, 0).

The helical product estimate gives p ≤ s. Completing the square gives

    4CD√d − νZ ≤ 4CD√d − 2νd ≤ 2C²D²/ν.

Consequently ∫p ≤ ∫s ≤ 2C²ν²B. For the other direction, integrate the exact equation Y′ + 2νZ = 2T(u). At every t in the window,

    Y(t) + ν∫₀ᵗ Z ≤ G + ∫₀ᵗ p ≤ G + ∫p.

Fourier Cauchy–Schwarz gives D² ≤ YZ. Bounding Y pointwise and ∫Z at the endpoint gives B ≤ (G + ∫p)²/ν⁴. These inequalities compare both observables with the registered action on the same samples and cutoffs. The signed rate vanishes on the exact shears in [Helicity bursts](T3_HelicityBursts.txt), including when their two helicity norms are large.

## The remaining Gaussian estimate

Fix an enstrophy threshold K > 0. On D ≤ K the pointwise square bound and the energy equality give

    ∫_{D≤K} s ≤ (2C²K/ν)∫D ≤ C²KE/ν².

For a tolerance η > 0 choose finite e and g with γ(Aᶜ) ≤ η for A = {E ≤ e, G ≤ g}. This is possible because the one Gaussian γ produces smooth data almost surely. Let W_n equal ∫_{D>K}p on A and zero outside A. One can also use ∫_{D>K}s on A. These variables are measurable by continuous dependence of the finite-dimensional Galerkin flow, Borel time thresholds and integration up to H(a). Wherever W_n < x on A,

    B_n ≤ (g + C²Ke/ν² + x)² / ν⁴.

A sufficient remaining estimate, for each η > 0, is a finite x > 0 for which arbitrarily late n satisfy

    E_γ[min(W_n,x)] ≤ η x.                                      (1)

Indeed γ(W_n ≥ x) ≤ E_γ[min(W_n,x)]/x. Rounding the action upper bound up to an integer gives γ(B_n > M) ≤ 2η at those cutoffs. The native cutoff-escape theorem then gives ordinary regularity almost surely. All exclusions and expectations refer to the original sample, including when W_n is defined using its evolved trajectory. Conversely E_γ[min(W_n,x)]/x ≤ b/x + γ(W_n > b) for any b ≥ 0. Since W_n ≤ 2C²ν²B_n, tightness of the actions along a subsequence supplies (1) on that subsequence. The capped test requires no finite mean for the full, uncapped action.

One concrete sufficient estimate uses the shells 2ʲK < D ≤ 2ʲ⁺¹K, j ≥ 0. On each shell integrate D only during positive signed surplus, where 2T(w) > νZ. If some η-independent exponent δ > 0 and finite L (which may depend on the band, K and viscosity) give

    E_γ[1_A ∫_{shell j, p>0} D] ≤ L 2^(−j) / (1+j)^(1+δ)

for all j on one unbounded set of cutoffs, then E_γ W_n ≤ (4C²KL/ν) Σ_j (1+j)^(−1−δ) there. Markov gives (1) by increasing x. The factor 2ʲ comes from D² ≤ 2ʲ⁺¹KD, so a bound on total burst duration by itself does not give this estimate.

## What the repository currently controls

- The occupation estimate (5) controls time above a helicity level and has a nonintegrable level tail. The shear computation shows why discarding the transfer sign can count activity with zero signed surplus. [Helicity bursts, §3 and the final example](T3_HelicityBursts.txt)
- The native high-mode energy and low-output tensor estimates control kinetic energy or transfer into a fixed low mode. The surplus in (1) involves three high frequencies and the critical derivative. [StrongMeasuremanDynamicalTail.lean](StrongMeasuremanDynamicalTail.lean)
- The Gaussian exponential estimate applies to a finite block of initial independent coefficients. The later burst observable uses the coupled evolution. A uniform positive-time density comparison would need additional hypotheses. [Gaussian tail bounds](StrongMeasuremanGaussianTailBounds.lean) · [Gaussian transport](T3_GaussianTransport.txt)
- The finer-cutoff defect bound assumes a successful observed-action test. It gives no probability for that test to pass at arbitrarily late cutoffs. Positive-mass helical tubes also leave an explicit open set outside their coverage. [Observed action](StrongMeasuremanObservedAction.lean) · [Helical coverage, §4](T3_HelicalCoverage.txt)

The native companion checks the square estimate, the moderate-time integral bound, the native torus action bound from its critical-energy envelope, both capped-mean inequalities and the implication to `TorusGaussian` almost-sure regularity on the fixed law. Its last theorem takes the band domination and capped expectation as premises. The identification of the physical envelope and the shell calculation above are written derivations. The probability estimate (1) has yet to be proved for the evolved Gaussian. [StrongMeasuremanHelicityConcentration.lean](StrongMeasuremanHelicityConcentration.lean)
