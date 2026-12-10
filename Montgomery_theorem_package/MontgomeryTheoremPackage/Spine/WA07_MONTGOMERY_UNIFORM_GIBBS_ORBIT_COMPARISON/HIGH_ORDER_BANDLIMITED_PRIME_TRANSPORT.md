# WA07-H4 high-order bandlimited prime transport

Status: B-Tier analytical construction.
Research donor: `PrimeConnectedFourthFlexibleLogSaving`.
Target: `CriticalHighShellCenteredPairSumFlexibleLaw`.

This route improves the older compact-Gevrey transport.  The old transport
paid an exponent (a>1) because compact spatial support forces only
subexponential frequency decay.  The present route keeps exact compact
frequency support and pays only an arbitrarily small logarithmic cost by
raising the order of the positive sinc kernel.

## 1. Positive bandlimited kernel family

For an integer (mge2), use the normalized time kernel

[
K_m(u)=c_mleft(rac{sin u}{u}ight)^{2m}.
]

It is nonnegative, even, integrable, and satisfies

[
K_m(u)ll_m (1+|u|)^{-2m}.
]

Its Fourier transform is the centered B-spline of degree (2m-1), hence is
compactly supported.  After rescaling, normalize the frequency multiplier
(M_m(v)) to satisfy (M_m(0)=1) and fixed compact support.

Set the dyadic wavelet multiplier

[
W_m(v)=M_m(v/2)-M_m(v).
]

By evenness and (C^2) regularity near zero,

[
W_m(v)=O_m(v^2).
]

Thus all deterministic zero-side estimates used by the current cubic
B-spline carrier persist for every fixed (m).

## 2. Physical truncation

The bandlimited kernel is not compactly supported in physical time.  Truncate
at

[
|u|le R_h,qquad
R_h=(log(2h))^alpha.
]

Because (K_m(u)ll |u|^{-2m}),

[
int_{|u|>R_h}K_m(u),du
ll_m R_h^{-(2m-1)}
=
(log(2h))^{-alpha(2m-1)}.
]

For the dyadic shell sum to absorb this tail it is enough to require

[
alpha(2m-1)>1.
	ag{T1}
]

This condition can be met with arbitrarily small (alpha>0) by choosing one
sufficiently large fixed (m).

## 3. Prime-window length

At arithmetic scale (X=e^B), frequency scale (h) corresponds to prime
window length (X/h).

After physical truncation, every actual prefix/window entering Abel summation
has length at most

[
L_hasymp rac{X R_h}{h}
=
rac{X}{h}(log(2h))^alpha.
]

Since (R_h=h^{o(1)}),

[
lograc{2X}{L_h}
=
log(2h)-alphaloglog(2h)+O(1)
asymp log(2h).
]

Thus the donor logarithm is unchanged up to fixed constants.

## 4. Fourth-moment transport cost

The finite Abel receiver has the schematic bound

[
|B_h(t)|
ll
X^{-1/2}L_h^{-1}
sum_{ellle L_h}|Delta_ell(n)|
+	ext{tail}.
]

Suppose the actual prime connected-fourth input is available with exponent

[
4+delta:
qquad
C_4^+(X,ell)
ll
rac{Xell}{log^{4+delta}(2X/ell)}.
]

After the RH-controlled mean and covariance terms are removed, the associated
fourth norm of each prefix is

[
|Delta_ell|_4
ll
(Xell)^{1/4}
log^{-1-delta/4}(2X/ell).
]

Minkowski and

[
L_h^{-1}sum_{ellle L_h}ell^{1/4}
asymp L_h^{1/4}
]

give

[
|B_h|_4
ll
h^{-1/4}R_h^{1/4}
log^{-1-delta/4}(2h).
]

Hence

[
int |B_h|^4
ll
rac{1}{
 h,
 log^{4+delta-alpha}(2h)
}.
	ag{T2}
]

So physical truncation costs only the logarithmic exponent (alpha), not a
full power (>1).

## 5. Parameter choice

Given any donor reserve (delta>0), choose for example

[
alpha=delta/4.
]

Then choose one fixed integer (m) so large that

[
rac{delta}{4}(2m-1)>1.
]

The transported zero-side reserve is

[
eta
=
delta-alpha
=
rac{3delta}{4}>0.
]

Therefore (T2) gives exactly the flexible H4 law

[
M_4(Y,h)
ll
rac{1}{
hlog^{4+eta}(2h)
}.
]

The tail condition (T1) is simultaneously summable across dyadic scales.

## 6. Consequence

The optimized prime route is therefore

[
oxed{
	ext{PrimeConnectedFourthFlexibleLogSaving}
Longrightarrow
	ext{CriticalHighShellCenteredPairSumFlexibleLaw}
}
]

after the explicit RH/Abel/connected-cumulant transport is formalized.

Thus the intrinsic prime-side logarithmic threshold is also (4+delta) for
some (delta>0).  The earlier (5+delta) endpoint is a stronger fallback
attached to the compact-Gevrey implementation, not a Montgomery requirement.

## 7. Formalization tasks

### HB01 — general positive sinc kernel
Construct (K_m), normalize it, and prove nonnegativity and
(O(|u|^{-2m})) tail.

### HB02 — compact B-spline multiplier
Identify the Fourier transform, compact support, (M_m(0)=1), boundedness,
and quadratic wavelet vanishing.

### HB03 — truncated physical tail
Prove the (R_h^{-(2m-1)}) tail estimate uniformly on the WA07 grid.

### HB04 — finite Abel transport
Express the truncated wavelet through actual `Chebyshev.psi` short-window
errors with total variation (O_m(1)).

### HB05 — cumulant transport
Preserve the signed connected fourth cumulant under the Abel combination.

### HB06 — exponent bookkeeping
Implement (T1)--(T2) and the parameter choice
(alpha=delta/4), (m>(1+4/delta)/2).

### HB07 — RH zero-side identification
Match the transported wavelet to the canonical zero pair-sum carrier and
absorb prime-power/archimedean remainders.

These are bridge/theoremic tasks.  The research input remains the actual-prime
connected-fourth (4+delta) saving.

## 8. Evidence boundary

No theorem in this note proves the connected-fourth donor.  No Montgomery
closure, native work pass, final certification, database admission, or
publication follows from this derivation.
