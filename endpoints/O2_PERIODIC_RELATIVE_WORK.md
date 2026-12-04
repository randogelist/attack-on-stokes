# O2 — periodic relative signed-work route

Status: A-tier target, **open** in dimensions d >= 5.
This note is an on-paper derivation and a source register, not a Lean
compilation, axiom audit, final certification or theorem-binary admission.
The native O2 target is unchanged: DimensionalGGHMMSM.HilbertAdmission
with the actual periodic squared critical Fourier charge.

## 1. Instantaneous obstruction beyond d=4

Put ell=d-4>0. Write

    E_m(v) = sum_{k != 0} (2 pi |k|)^m |vhat(k)|^2,
    W_ell(v) = -2 Re sum_{k != 0} (2 pi |k|)^ell
                   vhat(k)^* . [Fourier of (v . grad)v](k).

For solenoidal trigonometric polynomials the pressure term contributes
zero to the energy pairing. These are precisely the full-support
versions of the finiteSq and signedWork conventions in
Spine.Bridges.O2PeriodicSignedWork.

There are smooth mean-zero real solenoidal trigonometric polynomials
v_N on T^d with

    E_0(v_N) -> 0,
    E_2(v_N) -> 0,
    E_{ell+2}(v_N) -> H > 0,
    W_ell(v_N) -> J > 0.

Construction:

Take three distinct coordinate directions e1,e2,e3. On the frequency
triad p=e1, q=e2, r=p+q choose amplitudes

    A_p=e2, A_q=e3, A_r=-i e3,

and the conjugate amplitudes at negative frequencies. All other
amplitudes vanish. Every amplitude is transverse to its frequency.
With Fourier convention exp(2 pi i k.x), the unprojected negative
convection at k is

    -2 pi i sum_{h+l=k} (k.A_h) A_l.

Its real energy pairing is zero at p, -2 pi at q and +2 pi at r;
the negative frequencies give the same three values. Thus kinetic
work cancels exactly, but the weighted signed work is

    8 pi ((2 pi sqrt(2))^ell - (2 pi)^ell) > 0.

For a concentrated packet in all d dimensions, choose a nonnegative,
even, smooth bump phi supported in a small ball about zero and positive
near zero. For small delta>0 put

    B_delta(xi) = sum_{c in {+-p,+-q,+-r}}
        phi((xi-c)/delta) P_xi A_c,

where P_xi is the ordinary orthogonal solenoidal projector. The support
is away from zero, and B_delta(-xi)=conj(B_delta(xi)). Choose delta
small enough that only the exact center triads can contribute to
the continuous cubic convolution integral. In each contributing term
change integration variables by h=c+delta x, l=c'+delta y.
Continuity of the projectors, symbols and radial weights away from zero
and dominated convergence show that the weighted work, divided by
delta^(2d), tends as delta->0 to the discrete positive triad work times

    I_phi = integral integral phi(x) phi(y) phi(x+y) dx dy > 0.

Consequently fix one delta for which that continuous work J is strictly
positive; write B=B_delta. Set

    vhat_N(k)=N^(1-d) B(k/N).

Every v_N is a genuine finite Fourier polynomial, with the reality,
solenoidal and mean-zero conditions exact. Ordinary lattice Riemann
sums yield

    E_m(v_N) = N^(m+2-d) (H_m + o(1)),
    H_m = integral (2 pi |xi|)^m |B(xi)|^2 dxi,

and the double lattice sum in the cubic work gives

    W_ell(v_N) = N^(ell+4-d) (J + o(1)) = J+o(1).

Hence the four asserted limits hold, with H=H_{ell+2}. The use of
the Fourier polynomial permits all signed sums to be evaluated on any
finite cutoff containing its support.

Multiplication by a fixed positive amplitude M changes E_m by M^2 and
W_ell by M^3. Given nu>0 and any fixed absorption fraction eta, choose
M so M J > eta nu H. Then even as the H^1 norm tends to zero,

    W_ell(M v_N) - eta nu E_{ell+2}(M v_N)

has a strictly positive limit. In particular no pointwise upper bound of
the form eta nu E_{ell+2}+o(1) from small kinetic and gradient energies
alone can hold uniformly over physical smooth fields. This is a static
obstruction, not an actual trajectory sustaining positive work, not a
blow-up example, and not a refutation of eventual admission.

## 2. Relative temporal absorption

Let V_F(T,u) = integral_0^T (t/T)^(ell+1) E_{ell+2,F}(u(t)) dt.
Let W_F(T,u) be the matching time-weighted signed work.
Once the native finite-mode balance is calibrated, the existing
weighted estimate gives for T >= (ell+1)/nu

    nu V_F <= C(a)+W_F,  C(a)=(ell+1)||a||_2^2.

A sufficient depletion statement is: for each admissible a choose
0 <= eta < 1 (independent of T and the path). For every epsilon>0 and
arbitrarily large common T, for every native LH path p and finite F
there exists a finite G containing F such that

    W_G(T,p) <= eta nu V_G(T,p)+epsilon T.

It follows on those cutoffs that

    (1-eta) nu V_G(T,p) <= C(a)+epsilon T.

Since the time weight is at least 2^(-(ell+1)) on [T/2,T], monotonicity
of finite nonnegative Fourier energies and the extended nonnegative
integral limit yield

    (2/T) integral_{T/2}^T E_{ell+2}(p(t)) dt
       <= 2^(ell+2) (C(a)/T + epsilon)/((1-eta) nu).

Choose epsilon small and T large to obtain a strict common margin
below (nu/(2D))^2. The supremum over weak paths of the essential
infimum on (0,T) is then below that threshold: precisely native O2.

The scalar absorption and reduction to SignedWorkBudget are prepared
in Spine.Bridges.O2PeriodicRelativeWork at source commit
e67023a1280a9557795f50e7788c1410dc0626de. That module is uncompiled.

This relative condition can be stronger than eventual admission alone:
the anchored weight is positive at every positive time, and may require
integrable critical charge on an early singular prefix. The next
version should use a translated late window, calibrating its modal
balance on the original path without assuming smoothness before it.

## 3. Remaining gates

- Native finite-mode time identity (solenoidal weak momentum tests).
- Relative signed-work depletion on actual weak trajectories, not
  arbitrary fields; the packet obstruction rules out a static shortcut.
- Native E: work check of the O2 source chain after explicit worker
  assignment. Provider production certification remains separate.

No closure of universal O2 is asserted.
