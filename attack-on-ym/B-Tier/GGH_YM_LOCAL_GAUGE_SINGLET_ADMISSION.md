# GGH_YM_LOCAL_GAUGE_SINGLET_ADMISSION

B-Tier extension of GGH_FOURIERMAN_UNIFORM_SPECTRAL_GAP.md and
VACUUM_COLOR_LOCALIZATION.md. Exact finite-dimensional admission into
actual finite-lattice physical SU(2) gauge-invariant states, plus an
operator-moment receiver for the physical Gram comparison. Neither
continuum physical matching nor the NSE-only Yang-Mills obstruction is
closed. No new custom research axiom or Lean execution. The frozen GGH
root and parent MMSM goal are unchanged.

## 1. Finite GGH two-particle library (B42)

Keep the critical calibrated GGH tangent space X, L_u and K_u=L_u*L_u
from B33--B40. Take a real k-dimensional orthonormal tangent library
E=span(e_1,...,e_k). Complexify for the Fock model, and use an
orthonormal real basis T_b of su(2) with the invariant metric.
On the two-particle global adjoint-singlet subspace associated with E
the symmetric complex k-by-k matrices identify isometrically via

  M -> Psi_M = (1/sqrt(3)) sum_(i,j,b) M_ij
                     (e_i tensor T_b) tensor (e_j tensor T_b).

Indeed, symmetry of M makes the tensor bosonic, the invariant color
contraction makes it an adjoint singlet, and orthonormality gives
||Psi_M||²=||M||_F². For SU(2) the color invariant in two adjoint
factors is the scalar quadratic tensor. Only this two-particle
library is used; no admission of the full auxiliary Fock space
is claimed.

## 2. Actual lattice gauge-invariant realization (B43)

Keep the finite connected periodic spatial lattice, Kogut-Susskind
Hamiltonian H_h and actual normalized positive gauge-invariant ground
state Omega_h from B13 and B27. Write K_h=H_h-E0_h>=0,
mu_h=Omega_h² dHaar and c_h=g_h²/(2h), with the same unit round SU(2)
metric convention.

Choose a root and a spanning tree. Select k distinct chords (one
needs at least k independent graph cycles). For each chord take its
based fundamental holonomy U_i, with paths on the tree to and from
the chord endpoints. Every U_i transforms by the same root conjugation
under an arbitrary independent gauge transformation at each lattice
vertex. Write U_i=(a_i,v_i) as a unit quaternion, a_i real and
v_i in R³, a_i²+|v_i|²=1. Then

  v_i . v_j = (1/2) tr(U_i U_j^(-1))
                  - (1/4) tr(U_i) tr(U_j).

The trace identity follows from the real part of quaternion
multiplication; all traces here are fundamental SU(2) traces.
Thus f_M=sum_(i,j) M_ij v_i.v_j is a smooth observable invariant
under the full local lattice gauge group, even when the loops
are based at distinct original spatial locations and transported
to the common root. This is local GAUGE invariance, not spatial
locality: the connecting tree paths can be long. Wilson-loop
dressings implement the gauge transformation law exactly.

Let I_h M=(f_M-mu_h(f_M)) Omega_h. Its image is in the actual
physical vacuum-orthogonal Hilbert space, and each state is in the
operator domain of K_h (smooth on a compact manifold). The map
from the chosen abstract tangent coordinates to chord coordinates
is a construction choice. This alone does not intertwine the GGH
path dynamics, translations or physical Yang-Mills dynamics.
In particular the GGH physical/certificate time coordinates have
not acquired a quantum time identification.

## 3. Exact Haar packet covariance and electric form (B44)

Condition on all nonselected links. Each selected fundamental
holonomy is an independent Haar SU(2) variable under product
Haar on its chord: its dependence on that chord consists of
left and right multiplications and possibly inversion by fixed
group elements, hence a Haar-preserving isometry of round S³.
Other selected chords are not used in that holonomy.

For uniform q=(a,v) in S³, rotational symmetry gives
E v=0, E v_i v_j=delta_ij/4. The fourth-coordinate moments
E a²=1/4, E a⁴=1/8 give E |v|²=3/4,
E |v|⁴=5/8 and Var(|v|²)=1/16. For independent v_i,v_j,
E(v_i.v_j)²=3/16. The centered diagonal observables and the
unordered off-diagonal observables are pairwise orthogonal in
Haar L²: for distinct off-diagonal pairs at least one centered
independent vector occurs linearly, and a diagonal/off-diagonal
cross term also has a centered independent vector.

For complex symmetric M use the complex variance
Var(f)=E|f-E f|². The exact Haar form is

  C_Haar[M]=Var_Haar(f_M)
     = (1/16) sum_i |M_ii|²
            + (3/4) sum_(i<j) |M_ij|².                    (A1)

The coefficient 3/4 includes the two equal off-diagonal
entries of the symmetric matrix. Thus
(1/16)||M||_F²<=C_Haar[M]<=(3/8)||M||_F².

The selected-chord Haar Laplacian, negative sign for the
nonnegative generator, has eigenvalue 8 on |v_i|²-3/4
(a degree-two traceless spherical harmonic on S³), and
eigenvalue 6 on v_i.v_j for i!=j (two degree-one harmonics,
each eigenvalue 3). The Haar electric form on the selected chords
is therefore exactly

  D_Haar[M]=integral sum_i |grad_i f_M|² dHaar
       = (1/2) sum_i |M_ii|²
                 + (9/2) sum_(i<j) |M_ij|².              (A2)

In particular 6 C_Haar<=D_Haar<=8 C_Haar.
All tree-link derivatives are omitted from this selected-chord
form, not asserted to vanish.

## 4. Actual vacuum covariance and positive packet energy (B45)

From B27--B28, for each link at fixed other links its conditional
vacuum density relative to Haar satisfies
|log rho(x)-log rho(x')|<=B_h d(x,x'), B_h=2C_G/min(1,g_h²).
Set kappa_h=exp(-pi B_h) in (0,1]. Normalization and diameter
pi imply kappa_h<=rho<=kappa_h^(-1). This conditional bound is
inherited when conditioning on fewer other links by the tower
property (or by integrating positive conditional densities).

The joint conditional law of k selected chords, given all
nonselected links, thus lies between kappa_h^k and kappa_h^(-k)
times their product Haar law: successively use the single-chord
conditional bounds when factoring the joint density. The map
from chord variables to selected loop variables is a product
Haar-preserving isometry for each fixed nonselected configuration.
So comparison of nonnegative integrands and
Var(f)=inf_(z complex) E|f-z|² give

  kappa_h^k C_Haar[M]<=Var_mu_h(f_M)
                  <=kappa_h^(-k) C_Haar[M].              (A3)

The actual covariance operator C_h=I_h* I_h on symmetric
matrices with Frobenius inner product is consequently positive
definite, with
(kappa_h^k/16)I<=C_h<=(3 kappa_h^(-k)/8)I.
The physical map

  J_h=I_h C_h^(-1/2)

is an isometry into the actual locally gauge-invariant
vacuum-orthogonal finite-lattice Hilbert space. This is not
a mere positivity postulate for a scalar kernel.

The derivative integrand in the selected chord electric form
is a function of the selected holonomies, with norms unchanged
by the conditional isometries. In fact the round derivative
map v: S³->R³ satisfies Dv Dv*=I_3-vv^T. For real M,
z_i=sum_j M_ij v_j, one has
|grad_i f_M|²=4(|z_i|²-(v_i.z_i)²), and the complex case is
the sum for the real and imaginary parts. Thus the same
nonnegative integrand comparison as in A3 gives
E_mu sum_selected |grad_i f_M|²>=kappa_h^k D_Haar[M].
Using the full electric form from B13 and A2,

  <I_h M,K_h I_h M>/||I_h M||²
    >= 6 c_h kappa_h^(2k) =: alpha_h > 0                (A4)

for M!=0. Equivalently A_h=J_h* K_h J_h>=alpha_h I.
This is an actual positive compressed form-energy floor
independent of the total lattice volume for fixed h,g_h,k.
It is not a lower bound for the full physical spectral gap.
The packet subspace need not reduce K_h, and the floor may
deteriorate as h->0 or k->infinity.

## 5. Physical Hamiltonian moment matrices and leakage (B46)

On the coefficient space define the exact matrices
  D_h=I_h* K_h I_h,
  E_h=(K_h I_h)* (K_h I_h),
  A_h=C_h^(-1/2) D_h C_h^(-1/2)=J_h* K_h J_h,
  B_h^(2)=C_h^(-1/2) E_h C_h^(-1/2)=(K_h J_h)* (K_h J_h).

The notation B_h^(2) is a second moment, distinct from the
log-density Lipschitz constant B_h in A3. Smoothness of the
packet vectors ensures finiteness of both moments. The
ground-state transformed generator reads
  K_h(f Omega_h) = c_h Omega_h T_h f,
  T_h f= -sum_l Delta_l f
                -2 sum_l <grad_l log Omega_h,grad_l f>.
Hence D_h is c_h times the exact vacuum electric Gram matrix,
and E_h is c_h² times the vacuum Gram matrix of T_h applied
to the centered packet polynomials. These are quantities of
the actual interacting lattice Hamiltonian.

Let P_h=J_h J_h*, and R_h=(I-P_h)K_h J_h be the operator
leakage out of the packet subspace. Orthogonal decomposition
of K_h J_h=J_h A_h+R_h gives exactly

  B_h^(2)=A_h²+R_h* R_h.                                (A5)

Fix the reference energy m>0 used in the auxiliary GGH model,
and write q(x)=x/(m+x) for x>=0. Set
  Q_h=J_h* q(K_h) J_h.

A direct two-moment sandwich, valid for any finite isometry
J into the domain of a nonnegative self-adjoint Hamiltonian K
with A=J*KJ positive definite, is

  A (m A+B)^(-1) A <= J* q(K) J <= q(A),               (A6)

where B=(KJ)*(KJ). For the lower bound take the two operators
S=q(K)^(1/2)J and T=(K(m+K))^(1/2)J. The latter is defined
on Dom(K) by the spectral theorem. Their Gram matrices are
S*S=J*q(K)J, T*T=m A+B, and S*T=A. Positivity of the block
Gram matrix (or the orthogonal projection onto ran T) gives
the lower inequality. The upper bound follows from the
resolvent variational formula
  <z,(m+K)^(-1)z> =
    sup_w (2 Re<z,w> - ||(m+K)^(1/2)w||²)
with w in the form domain. For z=J x restrict w to ran J;
then J*(m+K)^(-1)J >= (m I+A)^(-1), proving the claim.
No unbounded operator product outside its domain is required.

If for some theta>=0 the relative leakage estimate
  R*R <= theta A(m I+A)                                (A7)
holds, (A5)--(A6) imply

  (1/(1+theta)) q(A) <= J* q(K) J <= q(A).              (A8)

Indeed mA+B<= (1+theta) A(m+A), and the two factors on
the right commute. Invert this positive operator order
and multiply by A. This is an exact bounded spectral
comparison without assuming that the packet is invariant.

At fixed lattice spacing there is also a finite-volume-independent
crude bound on the second moment if the selected loop support has
bounded size L (# distinct links). A fundamental loop uses each
tree link at most twice and each chord once. Differentiating its
matrix product once or twice in one invariant link direction
therefore bounds first and second derivatives of its quaternion
components by group constants. By the product rule and
sum_ij |M_ij| <= k ||M||_F, each selected-support link derivative
and Laplacian of f_M is bounded by C_G k ||M||_F; outside the
support they vanish. Using B27 and the bound on C_h^(-1/2),

  ||K_h J_h|| <= C_G c_h L k (1+B_h) kappa_h^(-k/2).

Hence A7 is valid, for example, with
  theta_h =
     C_G² c_h² L² k² (1+B_h)² kappa_h^(-k)
                        / [alpha_h(m+alpha_h)].
This supplies a strictly positive lower bound
  Q_h >= (alpha_h/((1+theta_h)(m+alpha_h))) I
for this finite packet. Its constants depend on loop support,
coupling, h and k and are not claimed uniform under regulator
removal. The exact leakage matrix is the sharper quantity.

## 6. GGH auxiliary Ritz matrix and two-way receiver (B47)

Let S_E=P_E sqrt(K_u)|_E, where K_u=L_u*L_u is the positive
GGH tangent operator and P_E is the orthogonal tangent
projection onto E. On the symmetric coefficient matrix
space the auxiliary two-particle energy Ritz operator is

  A_GGH M = m (S_E M + M S_E^T).

This follows from the two-particle tensor energy in B40.
For action F(u)<=M_budget,
A_GGH>=2m/K(M_budget) I, with K(M_budget) from B35.
This is a finite compression of the auxiliary energy, not
in general a compression of its bounded Cayley transform.

Suppose the actual physical first-moment comparison is
  a A_GGH <= A_h <= b A_GGH,  0<a<=b<infinity,
and A7 holds with theta. Operator monotonicity of q
(which follows directly by reversing the order of the
resolvents), and the scalar inequalities
q(a x)>=min(a,1)q(x), q(b x)<=max(b,1)q(x) give

  min(a,1)/(1+theta) q(A_GGH)
       <= J_h* q(K_h) J_h
       <= max(b,1) q(A_GGH).                           (A9)

The lower comparison in A9 gives a positive bounded-energy
observable floor on each action section, provided a,theta
are controlled uniformly there. A reducing-subspace or
uniform dense-coverage condition is still needed for a
physical spectral gap, as opposed to a bound on expectations
in represented states. Also q(A_GGH) generally dominates,
rather than equals, the compressed auxiliary Cayley operator
by A6. Thus A9 is stated for Ritz packets, not incorrectly
identified with a full auxiliary functional calculus.

For the obstruction direction only the upper energy
comparison is sufficient. Along the obstructed certificate
flow choose a subsequence u_j for which lambda_j=inf
spectrum(K_u_j) tends to zero (B39). Choose real unit tangent
vectors x_j with <x_j,sqrt(K_u_j)x_j> tending to zero.
Existence follows from the spectral theorem, or approximate
minimizers and the fact that K_u_j is real. Finite libraries
can contain these vectors or approximate them in norm to
the accuracy needed for their energy (each sqrt(K_u_j)
is a bounded operator, not necessarily uniformly bounded
over j). The normalized rank-one tensor x_j tensor x_j
has auxiliary two-particle energy tending to zero.
If a physically selected packet realization at regulators
h_j satisfies A_h_j<=b A_GGH,j with b bounded above, the
image of these tensors has physical form energy tending to
zero. By 1-exp(-tau x)<=tau x for x>=0, at fixed physical
tau>0 the physical normalized lattice correlations tend
to one. With B19's normalized continuum witness survival,
this excludes a positive gap in the correctly identified
continuum theory.

This reduces the sufficient obstruction comparison to
a first-moment inequality on actual finite Wilson-loop
states; leakage control is unnecessary for that direction.
It does not prove that inequality. A fixed finite
regulator/chord packet has the strict positive floor A4,
so cannot satisfy a uniform upper comparison to arbitrarily
small auxiliary energies. A changing physical realization
and a genuine regulator/volume limit are unavoidable.

## 7. Registered frontier and limitations

GGH_YM_PHYSICAL_PACKET_MOMENT_BRIDGE:

Construct a canonical physical selection of loop/curvature
packets from the actual GGH tangent directions, not arbitrary
basis labels. On a matched regulator diagonal prove:
  (positive sector) uniform lower energy comparison and
     relative leakage control (or an alternate exact Cayley
     lower bound), with uniform coverage for a full gap;
  (obstruction) upper energy comparison on a cofinal
     auxiliary low-energy two-particle sequence, with
     normalized physical continuum correlation survival.

The finite-lattice local gauge invariance and nondegenerate
covariance/isometric admission of any finite abstract
packet are derived here. The geometric/dynamical selection
of its physical image, energy comparability and normalized
continuum survival remain OPEN. Mere finite-dimensional
Hilbert-space isomorphism does not identify a time-dependent
NSE tangent vector with a physical Yang-Mills field.
In particular neither local gauge invariance nor exact
Haar covariance controls the long-range interacting
vacuum moment matrices relative to the GGH operator.

The new SU(2) loop construction and metric normalization
are choices for this extension, not a change to the GGH root.
No new axiom, Lean source, local or remote compilation,
hash audit, final certification, database admission or
published binary evidence.
