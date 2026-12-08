# Exact zero-derived diagonal resolvent and spectrum

Status: B-Tier prepared source, uncompiled.

The actual maximal graph T-zI has a bounded two-sided inverse exactly
when the complex parameter is uniformly separated from its real diagonal
values. The inverse is the bounded coordinate multiplier 1/(t-z).
The reverse separation bound follows by testing the inverse on unit
coordinate vectors. No spectral set is assumed.

For every nonreal z, the inverse has norm at most 1/|Im z|.
The resolvent identity is R(z)-R(w)=(z-w)R(z)R(w).

The spectrum, defined as the complement of the bounded-resolvent set of
this unbounded graph, equals the closure of its diagonal range. The
critical ordinate range is already closed by continuity of F and the
exact zero multiplicity provider. Hence under PLSI conservation the
spectrum consists precisely of the parameters z with F(i z)=0.

For B>0, the imaginary diagonal resolvent entry at iB is B/(B^2+t^2).
Its integral against the full zero-divisor ordinate counting measure
agrees with the registered AHVRPNT arithmetic limit and full logarithmic
derivative response at the same anchor, using the existing exact
resolvent decomposition, ordered readout limits and PLSI conservation.
Integrability is established via that decomposition. This is a
counting-measure Poisson readout, not yet a trace-class theorem for
the entire complex resolvent.

The family consequence is integrated by
MasterPackage.LanglandsResolventArithmetic.
ROOT_IFF_CONSEQUENCES_AND_RESOLVENT_FAMILY.

The zero-derived operator is not claimed to be the original prime-side
AHVR operator. Its equality or unitary equivalence to a separately
constructed AHVR operator, and an independent arithmetic construction of
the zero divisor, remain open. No new explicit axiom or sorry inserted.
No Lean/Lake/kernel execution. The original source and evidence remain
unchanged.

Source:
- MasterPackage/LanglandsDiagonalResolvent_uncompiled.lean
- MasterPackage/LanglandsResolventArithmetic_uncompiled.lean
- MasterPackage/LanglandsUnifiedSurface_uncompiled.lean

Native target (not submitted):
+MasterPackage.LanglandsResolventArithmetic_uncompiled:leanArts

Provider pin: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
