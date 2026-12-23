# PreLean pass 18 — direct/inverse envelope split for the one-prime bridge

Base: a6e35e1e423f85f99c1f333adef136f974d28f56
Target: CX_GIGA_GP(Wstar=A0*Zplus) -> selected-window denominator control -> M_URH
Mode: B-Tier / pre-lean

## 1. New source-level inference

The E01 sources already prove both sides of the volume quotient:

  Q_theta(i) := D.z(θ(i)) / D.z(1).

`Data.gp_direct` gives a `GPEnvelope` for Q_theta with local cost

  C_dir(p) = 2*gpIndex(nt,p)
    + 4*rowDim*m^2*t*gpUnit(p).

`Data.gp_inverse` gives a `GPEnvelope` for Q_theta^{-1} with local cost

  C_inv(p) = m*gpLiftCost(p)
    + rowDim*m^2*t*gpUnit(p).

Both GPEnvelope results expose one common multiplier H, an archimedean
bound and a p-adic bound for H times the displayed family.

`gp_joint` explicitly multiplies these two envelopes. If their multipliers
are Hdir and Hinv, the product family is identically 1 and its multiplier
is Hdir*Hinv. The resulting E01 scalar is

  W_E01 = gpPplus * Hdir * Hinv.

This gives the natural analytic factorization candidate

  A0 = gpPplus * Hdir,   Zplus = Hinv,
  Wstar = A0 * Zplus.

Do not identify these with the separately named analytical A0/Zplus
until their definitions and normalizations are authenticated. The
factorization is an explicit gate, not a consequence of matching names.

## 2. Two local quotient inequalities follow in the correct direction

`gp_forced` gives

  ||i(gpPplus)|| <= exp(-2*forcedCost(p)),
  forcedCost(p) = rowDim*m*k*gpForced(p).

Combining it with `gp_direct` yields

  ||i(A0 * Q_theta(i))||
    <= exp(C_dir(p) - 2*forcedCost(p)).

`gp_inverse` yields

  ||i(Zplus / Q_theta(i))|| <= exp(C_inv(p)).

These are precisely the two local quotient directions used in the
existing `OnePrimeDenominatorTransfer` setup. Crucially, this does not
reverse `GPFit.inv`; it uses the separately proved direct and inverse
volume envelopes.

The E01 budget identity `gp_absorb` states

  C_dir(p) + C_inv(p) - 2*forcedCost(p) <= gpTableCost(p).

Thus, defining

  2*e(p) = C_dir(p) - 2*forcedCost(p),
  E(p) = C_inv(p),

gives `2*e(p)+E(p) <= gpTableCost(p)`, exactly the exponent controlled
by the native fixed-scalar certificate.

## 3. Lean pre-lean module

`URHGIGAPreLean/GIGAOnePrimeEnvelopeBridge.lean` exposes:
- `GIGAOnePrimeFactorization`: both GPEnvelope multipliers and the
  explicit A0/Zplus/Wstar identities;
- `A0_volumeQuotient_local`: first local quotient bound;
- `Zplus_inverseVolumeQuotient_local`: second local quotient bound;
- `onePrime_cost_le_nativeTable`: the exact cost absorption;
- `prescribed_scalar_factorization`: the fixed-scalar gate.

The module is not compiled. Its GPEnvelope premises are intended to be
instantiated directly from `Data.gp_direct` and `Data.gp_inverse`.

## 4. What this reduces

Once the exact analytic A0/Zplus definitions are identified with the
two envelope multipliers, the selected-prime local hypotheses no longer
need a new reciprocal-control theorem. They follow from existing
GPFit source results for every prime, hence also at the maximizing
prime selected by `OnePrimeSelection`.

The remaining one-prime work is now:
1. authenticate A0=gpPplus*Hdir and Zplus=Hinv under the actual
   analytic normalization;
2. identify the local costs with the `s_p`, `omega_p` and correction
   terms in the selected denominator argument;
3. compose `one_prime_controls_all` with the exact selected-window
   remainder theorem;
4. connect the resulting zero-defect/window statement to M_URH and
   its all-row/selectedUniversal coverage.

## 5. Evidence boundary

- `gp_direct`, `gp_inverse`, `gp_forced`, `gp_absorb` source inspected;
- local quotient derivation complete on paper conditional on exact
  factor identification;
- `GIGAOnePrimeEnvelopeBridge.lean` prepared, not compiled;
- no WX parent promoted to BX;
- no worker assignment or CI submission;
- no CX-only URH theorem established.

Remaining WX endpoints: 3.