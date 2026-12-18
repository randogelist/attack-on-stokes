# Herglotz sign test for the OZDI P-functional

Status: supporting analysis only; not part of the active receiver route.

For
  H_P(z)=Σ_(n≥0) b_P(n)/(1-z/(n+1)^2),

if the coefficients are real and nonnegative, H_P is Herglotz.
Conversely, under the usual convergence assumptions, the Herglotz
property forces the residues at the positive-square poles to have
the corresponding nonpositive sign, hence b_P(n)≥0. The analogous
anti-Herglotz statement holds for nonpositive coefficients.

This is only a restricted sign-cone criterion. General evaluated
polynomial gradients can produce mixed-sign coefficients, so the
criterion does not handle arbitrary relations. Herglotz functions
may also have real-axis poles; the Herglotz property alone does not
remove the square-pole residues.

## Retired route: Dual Hermite–Biehler

The former dual-HB proposal required both P-dependent functions
S(z)(1+iH_P(z)) and S(z)(1-iH_P(z)) to satisfy weak reflection
inequalities for every numerical relation P. Those hypotheses were
not derived from Dedekind RH or another independent literature
theorem. They effectively packaged the missing analytic receiver.

This route is removed from the active proof architecture. The
historical R06/RR source files are retained for audit only and must
not be imported into the active FDSN_OZDI_TRANSFER target.

The active receiver is direct FunctionalRigidity or the weaker
P-functional boundary-boundedness statement, derived from an
independent explicit-formula or completed-zeta estimate.
