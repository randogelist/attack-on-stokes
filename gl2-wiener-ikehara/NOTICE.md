# Source attribution and changes

The project sources are taken from [randogelist/attack-on-stokes](https://github.com/randogelist/attack-on-stokes/tree/2aac939a1286effd5f85ad525bc0d348570ee297).

The KTheta6N PNTA sources credit the contributors to [mo271/PrimeNumberTheoremAnd](https://github.com/mo271/PrimeNumberTheoremAnd/tree/04d81b2a68ea3548b9990813fdc463c78511f412), distributed under the Apache License, Version 2.0. The license text is included in LICENSE-Apache-2.0.txt.

LocalKernel, LocalLimit and ShortInterval adapt the positive Fourier kernel, the filtered summability argument and the short interval comparison from KTheta6N.Spine.PNTA_Wiener. The new proofs restrict the test function to an arbitrary small band and use finite sums to pass an eventual bound to the edge. The native single-file version contains the same adaptations.

The standalone version combines the two auxiliary PNTA Mathlib modules, PNTA_Sobolev, PNTA_Fourier, PNTA_SmoothExistence and the Wiener module through the general theorem. The imports and historical file notes are consolidated. The prime number theorem applications are omitted. The GL₂ proposition definitions are selected from GL2AdjointMismatchImprovement/Spine/Boundary.lean, and the smoothing interface and squeeze from GL2PairingData/Spine/Tauberian.lean. These files are combined in separate sections. The standalone file includes the Apache license text.

Mathlib and Batteries are referenced as imports. The native configuration uses the repository's existing NativeMathlib433 path.
