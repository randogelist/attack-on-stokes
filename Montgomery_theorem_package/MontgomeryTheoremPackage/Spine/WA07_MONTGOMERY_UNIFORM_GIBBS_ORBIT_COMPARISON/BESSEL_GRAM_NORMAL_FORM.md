# WA07 — Bessel Gram / thermodynamic zero-loss normal form

Status: B-Tier analytical derivation. This is a normal form for the active
WA07 research leaf; it is not a proof of that leaf.

## 1. Half-Gibbs Fourier vector

For a finite harmonic packet write

[
X(t)=sum_{j=1}^n r_jcos(gamma_jt-eta_j).
]

Put

[
F_lambda(t)=exp!left(rac{lambda}{2}X(t)ight).
]

Its Fourier expansion is

[
F_lambda(t)
=sum_{mathbf minmathbb Z^n}
c_{mathbf m}(lambda)e^{i(mathbf mcdotgamma)t},
]

with

[
c_{mathbf m}(lambda)
=
prod_j I_{m_j}(lambda r_j/2)e^{-im_jeta_j}.
]

The coefficient vector (c_lambda) is in (ell^2(mathbb Z^n)).

## 2. Block Gram operator

For a time block (I=[A,B]), define

[
K_I(omega)=|I|^{-1}int_I e^{iomega t},dt
]

and the positive Gram kernel

[
G_I(mathbf m,mathbf n)
=
K_I((mathbf m-mathbf n)cdotgamma).
]

Then

[
M_I(lambda)
=
|I|^{-1}int_I e^{lambda X(t)}dt
=
langle c_lambda,G_Ic_lambdaangle.
]

This is an exact positive quadratic form; no absolute-value expansion is
introduced.

## 3. Torus norm

On the full product torus, Parseval gives

[
M_{m tor}(lambda)
=
|c_lambda|_2^2.
]

Equivalently, coordinatewise,

[
sum_{minmathbb Z} I_m(a)^2=I_0(2a),
]

so

[
|c_lambda|_2^2
=
prod_j I_0(lambda r_j).
]

Therefore the pressure difference is exactly

[
P_I-P_{m tor}
=
log
rac{langle c_lambda,G_Ic_lambdaangle}
     {|c_lambda|_2^2}.
]

WA07 is thus a free-energy statement for one explicit vector in one explicit
Gram operator.

## 4. Directional zero-loss form

Define the Rayleigh ratio

[
mathcal Q_I(c)
=
rac{langle c,G_Icangle}{|c|_2^2}.
]

The active WA07 root requires only:

### Upper-shell sector

[
logmathcal Q_I(c_q)
le o(S_q).
]

### Positive-face sector

[
-logmathcal Q_I(c_q)
le o(S_q).
]

Here (S_q) is the registered request pressure scale.

This is strictly weaker than

[
|G_I-I|_{m op}	o0,
]

and weaker than a two-sided near-isometry on all vectors. Only the canonical
Bessel Gibbs vector must have zero free-energy loss.

## 5. Relation-cloud equality

Expanding the quadratic form gives

[
langle c,G_Icangle
=
|c|_2^2
+
sum_{mathbf m
emathbf n}
c_{mathbf m}overline{c_{mathbf n}}
K_I((mathbf m-mathbf n)cdotgamma).
]

Thus the earlier relation cloud is simply the normalized off-diagonal Gram
quadratic form

[
mathcal R_I
=
rac{
langle c,(G_I-I)cangle
}{
|c|_2^2
}.
]

Hence

[
mathcal Q_I(c)=1+mathcal R_I,
qquad
P_I-P_{m tor}=log(1+mathcal R_I).
]

The two WA07 descriptions are exactly the same problem.

## 6. King orbit-closure decomposition

For a fixed finite zero packet, let (H) be the closure in the product torus
of the one-parameter orbit

[
tmapsto(e^{igamma_1t},ldots,e^{igamma_nt}).
]

Let (P_{m full}), (P_{m King}), and (P_{m block}) denote Gibbs
pressures on the full torus, Haar measure on (H), and the finite time block.

The exact decomposition is

[
P_{m full}-P_{m block}
=
(P_{m full}-P_{m King})
+
(P_{m King}-P_{m block}).
]

The first term is exact-relation loss. The second is finite-block
equilibration / near-relation loss.

WA07 does not need either term to vanish separately. It needs only their
total directional free-energy loss to be (o(S_q)).

This is why the singular endpoint is stronger structurally than carrying two
independent assumptions called "relation loss" and "mixing loss."

## 7. Junction with GP/HVR/King

The project GP/HVR/King machinery is naturally relevant at this point:

- GP/HVR supplies positive Gram forms and spectral coordinates.
- King orbit closure identifies the exact compact subgroup selected by integer
  relations.
- Bessel localizers supply the canonical coefficient vector (c_lambda).

What is *not* presently supplied is the critical quantitative estimate

[
log
rac{langle c_lambda,G_Ic_lambdaangle}
     {|c_lambda|_2^2}
=o(S_q)
]

in the required direction, uniformly over the moving WA07 packet family.

Thus a positivity theorem, an exact relation classification, or qualitative
unique ergodicity alone does not close WA07.

## 8. Strongest single research target

The active research leaf can equivalently be named

[
oxed{
	ext{WA07_BESSEL_GRAM_FREE_ENERGY_ZERO_LOSS}
}
]

or

[
oxed{
	ext{CRITICAL_DIRECTIONAL_BESSEL_RELATION_ZERO_LOSS}.
}
]

They are the same normal form.

The first name is preferable for operator/King/GP work.
The second is preferable for number-theoretic relation/correlation work.

## 9. Donor comparison

- ELI attacks the lower/positive-face Rayleigh ratio at subcritical zero
  height, but does not currently control the high-shell upper ratio.
- Signed block moments attack the high-shell upper ratio but do not alone
  force the positive-face saturation ratio.
- A critical-rate all-order Hardy--Littlewood theorem can attack the same
  Gram defect after explicit-formula transport, but fixed-system Master
  convergence is too weak.
- A full operator norm estimate for (G_I-I) would be more than WA07 asks
  for and is not the optimal target.

The canonical Bessel vector Rayleigh quotient is therefore the narrowest
single operator target currently identified.
