# PreLean pass 19 — all-prime local quotient control from the paired envelopes

Base: f4a8414a8d0e08063579feb0bae2dc270521e232
Target: CX_GIGA_GP(Wstar=A0*Zplus) -> selected denominator control -> M_URH
Mode: B-Tier / pre-lean

## 1. The key distinction

Pass 17 correctly found that GPFit.inv alone does not reverse to an upper
bound for the original ratio. Pass 18 found a different route: the
existing gp_direct and gp_inverse theorems are paired GPEnvelope
estimates for reciprocal volume quotients. They provide both local
directions with their own common multipliers.

Set Qθ(i)=D.z(θ i)/D.z(1). The source theorems give:
  GPEnvelope(A_dir, C_dir, Qθ),
  GPEnvelope(A_inv, C_inv, Qθ^{-1}),
where
  C_dir(p)=2*gpIndex(nt,p)+4*rowDim*m^2*t*gpUnit(p),
  C_inv(p)=m*gpLiftCost(p)+rowDim*m^2*t*gpUnit(p).

Write Hdir and Hinv for the actual multipliers in these two envelopes.
gp_joint multiplies the envelopes, so its common multiplier is
Hdir*Hinv and its product family is identically 1.

## 2. Analytic factor split

The natural fixed-scalar factorization is
  A0 = gpPplus * Hdir,
  Zplus = Hinv,
  Wstar = A0 * Zplus.

This split aligns the two local quotient estimates with the one-prime
denominator argument. It is an explicit normalization gate: the actual
analytical definitions of A0 and Zplus must be shown to equal these same
envelope multipliers for one common Data, GPFit twist, row basis and
normalization.

## 3. Derive both local inequalities at every prime-place embedding

gp_forced gives
  ||i(gpPplus)|| <= exp(-2*forcedCost(p)),
  forcedCost(p)=rowDim*m*k*gpForced(p).

Combining with the direct envelope:
  ||i(A0*Qθ(i))|| <= exp(C_dir(p)-2*forcedCost(p)).

The inverse envelope gives:
  ||i(Zplus/Qθ(i))|| <= exp(C_inv(p)).

gp_absorb gives
  C_dir(p)+C_inv(p)-2*forcedCost(p) <= gpTableCost(nt,p).

These estimates hold for every i : PrimePadicIso, not just a single
selected prime. Once the factor split is authenticated, the selected
local hypothesis in OnePrimeSelection is automatic at the maximizing
prime. The max-ratio step is then finite combinatorics; it no longer
needs a new arithmetic prime or twist construction.

## 4. Consequence for the one-prime denominator transfer

Define local costs
  2*e(p)=C_dir(p)-2*forcedCost(p),
  E(p)=C_inv(p),
  omega(p)=2*e(p)+E(p)+log(p)/p^2.

The two envelope estimates give the two local quotient inequalities;
the norm relation identifies their sum with the normalized denominator
contribution s(p). The positive correction log(p)/p^2 gives the strict
allowance once s(p)<=2e(p)+E(p) is established.

Then OnePrimeSelection is instantiated by choosing a maximizer of
s(p)/omega(p) on the finite denominator support. Since the local
inequality is available at every prime, the selected-local condition
does not require a separate prime-window witness. one_prime_controls_all
then bounds the full denominator contribution.

The exact conversion from p-adic norm inequalities to the source's
normalized s(p) valuation, including the sum over embeddings above p,
must be written explicitly. It is not silently identified here.

## 5. Lean artifact

URHGIGAPreLean/GIGAOnePrimeEnvelopeBridge.lean exposes:
- GIGAOnePrimeFactorization, with Hdir/Hinv and exact A0/Zplus/Wstar
  identities;
- A0_volumeQuotient_local;
- Zplus_inverseVolumeQuotient_local;
- onePrime_cost_le_nativeTable;
- prescribed_scalar_local_from_factors.

The module is pre-lean only. It has not been compiled. The record's
factorization fields are the open analytic identification, not proven
from notation or from gp_joint alone.

## 6. Active WX register

WX01 — authenticate the analytic factor split and the norm-to-s_p
conversion, then connect the resulting denominator/window bound to the
signed M_URH integrated potential.
WX02 — RowCalibration for the actual selectedUniversal obstruction rows.
WX03 — exact two-way Coverage for the selected receiver.

CORRECTION to pass 17: the failure of GPFit.inv to reverse remains
correct, but it does not account for the paired gp_direct/gp_inverse
envelopes. Those existing theorems supply both directions after their
common multipliers are identified with A0 and Zplus.

## Evidence

- gp_direct, gp_inverse, gp_forced, gp_absorb source inspected;
- local quotient estimates derived on paper conditional on the exact
  analytic factorization;
- finite max-ratio lemma already present;
- no Lean compilation, worker assignment or CI submission;
- no endpoint promoted to BX and no CX-only URH theorem established.

Remaining WX endpoints: 3.