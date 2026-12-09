# WA07 critical directional Bessel-relation zero loss

Status: B-Tier analytical reduction. No Lean compilation or proof closure is
claimed by this file.

## 1. Finite packet polar form

For one finite packet write

[
X(t)=sum_{j=1}^n(c_jcos(gamma_jt)+s_jsin(gamma_jt))
    =sum_{j=1}^n r_jcos(gamma_jt-eta_j),
]

where (r_j=(c_j^2+s_j^2)^{1/2}). Terms with (r_j=0) are harmless.

For a real nonnegative tilt (lambda),

[
e^{lambda X(t)}
=prod_j e^{lambda r_jcos(gamma_jt-eta_j)}.
]

## 2. Bessel Fourier expansion

Using

[
e^{zcos	heta}
=sum_{minmathbb Z} I_m(z)e^{im	heta},
]

the finite product has the absolutely convergent expansion

[
e^{lambda X(t)}
=
sum_{mathbf minmathbb Z^n}
left(prod_j I_{m_j}(lambda r_j)e^{-im_jeta_j}ight)
e^{it,mathbf mcdotoldsymbolgamma}.
]

For a finite interval (I=[A,B]), let

[
K_I(omega)=rac1{|I|}int_I e^{iomega t},dt.
]

Then

[
|K_I(omega)|
le minleft(1,rac{2}{|I|,|omega|}ight)
quad(omega
e0).
]

Therefore the actual block moment is

[
M_I(lambda)
=
sum_{mathbf minmathbb Z^n}
B_{mathbf m}(lambda)
K_I(mathbf mcdotoldsymbolgamma),
]

where

[
B_{mathbf m}(lambda)
=
prod_j I_{m_j}(lambda r_j)e^{-im_jeta_j}.
]

The full-torus moment is exactly the zero mode

[
M_{m tor}(lambda)
=
B_{mathbf0}(lambda)
=
prod_j I_0(lambda r_j).
]

Thus

[
P_I-P_{m tor}
=
lograc{M_I}{M_{m tor}}.
]

This is the exact algebraic location of WA07.

## 3. Normalized relation cloud

Put

[
mathcal R_I
=
sum_{mathbf m
e0}
rac{B_{mathbf m}(lambda)}{B_{mathbf0}(lambda)}
K_I(mathbf mcdotoldsymbolgamma).
]

By conjugate symmetry the total satisfies

[
1+mathcal R_I
=rac{M_I}{M_{m tor}}>0.
]

Hence

[
P_I-P_{m tor}=log(1+mathcal R_I).
]

The active WA07 root needs only the following directional estimates.

### High-shell requests

[
log(1+mathcal R_I)
le o(k_h),
qquad
k_hasymplog(Yh).
]

### Positive-face requests

[
-log(1+mathcal R_I)
le o(lambda_H A(H)),
]

with (Hasymplog Y),
(lambda_Hasymp Hlog H), and
(A(H)sim(log H)^2/(2pi)).

No reverse inequalities are needed.

## 4. Why absolute relation counting fails

Bounding

[
sum_{mathbf m
e0}
left|rac{B_{mathbf m}}{B_{mathbf0}}
K_I(mathbf mcdotoldsymbolgamma)ight|
]

is too strong. The Li_87 crowding calculation in the project shows that at
the logarithmic moment orders needed for the upper receiver, the absolute
mass of near-equal tuple sums is much larger than the Gaussian target.

Therefore WA07 must exploit the signed/complex phases of the relation cloud.
The correct target is cancellation after summation, not exclusion of every
near relation.

## 5. Relation to ELI

Lamzouri's ELI gives a lower bound for each nonzero integer linear form in
zero ordinates. In his Proposition 3.1 (arXiv:2311.04860), this is sufficient
to compare the low-zero moment generating function with the independent
Bessel model in the subcritical range
(Tle(log X)^{1-arepsilon}).

This directly calibrates the positive-face side of WA07.

It does not settle the high-shell side. The high-shell packet family reaches
frequencies and moving moment orders outside that low-zero approximate
independence regime, and the project Li_87 calculation shows why merely
taking absolute values after an ELI denominator bound cannot close the gap.

Nathan Ng, arXiv:2505.11295, Section 8, explicitly asks whether the matching
Montgomery upper bound follows from ELI. Thus the current project split agrees
with the external analytical frontier.

## 6. Master/Hardy--Littlewood route

The prime-side route should be viewed as an alternative evaluation of the same
relation cloud after explicit-formula transport.

The existing project theorem

[
	ext{fixed-system affine HL}
iff
exists B(X)	oinfty;	ext{SlowUniform}(B)
]

is insufficient because (B(X)) may grow arbitrarily slowly.

WA07 requires a prescribed critical budget large enough for:

1. logarithmic-order high-shell moments;
2. all active dyadic shells on each large block;
3. the low-face packet with (N(H)asymp Hlog H) coordinates.

The PrescribedPolynomialBudget module already proves the generic mechanism
that a quantitative power rate with controlled task dependence yields an
explicit growing budget. The missing arithmetic theorem is therefore a
critical-rate signed all-order correlation estimate matched to the WA07
packet encoding.

## 7. Exact research target

The singular research target can now be stated as:

[
oxed{	ext{CRITICAL_DIRECTIONAL_BESSEL_RELATION_ZERO_LOSS}}
]

for the concrete `canonicalMontgomeryCriticalFamily`.

Everything else in the strongest ordinary route is either:

- finite Bessel calculus;
- actual-zero packet construction;
- RH explicit-formula identification;
- deterministic Chernoff/local reproduction;
- Gibbs saturation;
- cubic sign transfer; or
- the already formal WA04 -> WA01 receiver.

The research problem is therefore concentrated in one signed relation-cloud
estimate, not in five separate Montgomery assumptions.
