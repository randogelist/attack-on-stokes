# WA07-F — relation-quotient Chen entropy

Status: B-Tier analytical/theorem-port refinement.

## 1. Why product entropy is not intrinsic

For one finite retained zero set and coordinatewise Fourier budget B, the
crude Chen localization cost uses

  Ent_prod(B)=product_gamma B_gamma

(up to harmless 2B+1 conventions).

This counts bounded integer Fourier modes coordinate-by-coordinate.

But the orbit sees a mode k only through its real frequency

  omega(k)=sum_gamma k_gamma gamma.

If k-k' is an exact integer relation, then

  omega(k)=omega(k').

When the target quarter phase is compatible with every exact relation, the
two modes also carry the same target phase. Therefore they should be grouped
BEFORE the localization estimate.

## 2. Quotient mode set

Let

  K_B={k in Z^S: |k_gamma|<=B_gamma}.

Define

  k ~ k'  iff  omega(k)=omega(k').

equivalently k-k' lies in the exact relation lattice.

The intrinsic finite Fourier complexity is

  QEnt(B)=#(K_B / ~)

or equivalently the number of distinct real frequencies omega(k) generated
by the bounded mode box.

Always

  QEnt(B) <= #K_B <= product_gamma (2B_gamma+1).

The inequality can be strict by an arbitrarily large factor when many exact
relations are present.

## 3. Compatible exact relations disappear from localization

For a quarter-compatible exact relation r,

  sum r_gamma is divisible by four.

Hence the target phase factor satisfies

  exp[-2 pi i * (-1/4) sum r_gamma]=1.

So all bounded modes in one exact-frequency class have the same target phase.
Their Fourier coefficients may be summed inside that class before any
absolute localization estimate.

Thus exact compatible relations are not a Diophantine obstruction and need
not increase the localization mode count.

## 4. Refined localization term

The natural Chen localization cost is therefore expected to have the form

  C * Mass * QEnt(B)/(L*Delta),

where Delta lower-bounds differences between DISTINCT nonzero orbit
frequencies represented by the quotient classes.

This replaces

  C * Mass * product B_gamma/(L*Delta).

The finite-Fourier approximation term is unchanged.

## 5. Relation-quotient sparse scalar law

For sparse budgets B_gamma>=0, omit B_gamma=0 coordinates as before.
On retained coordinates define QEnt(B) by exact-frequency classes.

The refined total cost is

  Cost_quot
    = 2*omittedMass
      + retainedApproximation
      + Mass * QEnt(B)/(Y_face*Delta).

The corresponding face research law asks that this normalized cost be
arbitrarily small at cofinally large selected heights after choosing one
critical-time slack.

This law is no stronger than the current sparse scalar law because

  QEnt(B) <= product_(B_gamma>0)(2B_gamma+1),

and after constant-factor budget conventions the current product entropy is
a sufficient upper model.

## 6. Potential rank compression

If the exact relation lattice has rank N-r and admits a controlled integral
quotient basis, QEnt(B) behaves roughly like a polynomial of degree r in the
budget rather than degree N.

Thus the effective Diophantine dimension is the rank of the zero-ordinate
group seen by the retained packet, plus lattice-height losses.

This is the correct place for Smith/Hermite normal form machinery.

Important: rank alone is not sufficient. A badly conditioned integral basis
can enlarge the image box. Any rank-based donor must retain quantitative
lattice-height information.

## 7. Generic Chen theorem-port formulation

The clean external theorem should be stated after grouping equal Fourier
frequencies:

  GENERIC_QUOTIENT_WEIGHTED_COMPATIBLE_CHEN

with localization loss proportional to the number (or l1 coefficient mass)
of distinct nonzero grouped frequencies, not the raw Cartesian mode-box
cardinality.

Chen's dependent proof already groups exact-frequency classes conceptually.
The project still owes a literal reconstruction showing the grouped
coefficient l1 bound with the chosen positive trigonometric localizer.

## 8. Consequence for WA07

If the quotient-port reconstruction succeeds, the face side weakens from

  sparse product entropy

to

  sparse relation-quotient entropy.

This does not affect the upper canonical Dini component.

The one-scalar D_WA07 organization remains valid after replacing the face
cost by the smaller quotient cost.

## 9. Evidence boundary

No asymptotic rank or lattice-height theorem for actual zeta-zero ordinates
is claimed. This is a theorem-port/normal-form refinement, not closure of the
face arithmetic input.
