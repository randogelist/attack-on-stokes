# KINGS_CARDINAL_SPECTRUM_THEOREM

Status: B-Tier frozen target for ROYAL_COURT_IDENTITIES. Mathematical specification, not a Lean theorem declaration.

## Definitions

Fix b >= 2, sigma in [0,1], and a countable subfield K of C (or a countable field with its fixed embedding into C). Use the existing FRONTDOOR code space C(b,sigma), H(b,sigma), and its unique real readout x_b. Let I be the countably infinite primitive Dirichlet character / odd-weight index set. For i=(chi,k), k>=1, use exactly the KINGS deformed coordinates:

    F_i(x_b(c)) = L(2k+1,chi) + sum_(j>=1) c_j/q_j L(2k+2j+1,chi),
    q_j = b^(3^(j+1)) + 1.

The Lean source uses zero-indexed variable digits. For T subset H(b,sigma), let

    F(T) = { F_i(x) : x in T, i in I },
    L_K(T) = K(F(T)),
    d_K(T) = trdeg_K L_K(T),
    c = 2^aleph0.

The generated field uses only the deformed L-values. Independence of the original real parameters together with those values is not asserted.

## Frozen root

For all b, sigma, K as above:

(A) For every uncountable S subset H(b,sigma) and every fixed i in I,

    |F_i(S)| = |S|
    trdeg_K K(F_i(S)) = d_K(S) = |S|.

(B) For every uncountable analytic S subset H(b,sigma), there exists a single compact perfect P subset S such that

    P is homeomorphic to {0,1}^N,
    |P| = c,
    (F_i(x))_((x,i) in P x I) is algebraically independent over K.

(C) For that same P,

    d_K(empty) = 0,
    for all nonempty T subset P, d_K(T) = max(aleph0, |T|),
    arbitrarySpectrum(P,K) = {0} union {kappa : aleph0 <= kappa <= c},
    analyticSpectrum(P,K)  = {0, aleph0, c}.

Here arbitrarySpectrum ranges over ALL subsets T of P. analyticSpectrum ranges only over analytic subsets T of P. The real line is the ambient Polish space; for closed P, relative analytic sets agree with the corresponding ambient analytic subsets. In particular with sigma=0 all subsets in (C) have Hausdorff dimension zero when nonempty.

(D) On that same P,

    CH
      iff c = aleph1
      iff arbitrarySpectrum(P,K) = analyticSpectrum(P,K)
      iff arbitrarySpectrum(P,K) = {0, aleph0, c}
      iff there is no T subset P with aleph0 < d_K(T) < c.

Also not CH iff there exists T subset P with aleph0 < |T| = d_K(T) < c.
The analytic restricted cardinal dichotomy MCH_analytic (every analytic subset is countable or of size c) holds without CH. For any specified continuum value kappa, the hypothesis c=kappa specializes the arbitrary spectrum to {0} union [aleph0,kappa]. For finite n>=1, c=aleph_n gives exactly {0,aleph0,...,aleph_n}; these are conditional specializations, not assertions about which continuum value holds.

## Scope and proof strength

All quantifiers and conclusions above are intended under classical set theory. The proof uses the exact KX04 complex polynomial fibers plus continuity, standard cardinal and field theory, the analytic perfect-set theorem and a countable-relation Cantor fusion. It does not decide CH, its negation or any specific continuum value. It does not claim that every arbitrary uncountable parameter set contains a perfect subset. It does not assert preservation of positive Hausdorff dimension or Hausdorff measure by the fusion. The unrestricted spectrum is stronger than the analytic spectrum exactly when CH fails. The geometric perfect set P and all its arbitrary subsets must not be conflated.

## Donors and formal gates

Parent donor pin: 3fac855b3e2f7ca139fc0705f389ef75644b4432. The exact native root is KINGS_THEOREM_unconditional_candidate; its work receipt is [here](../KINGS_THEOREM/KX_FULL_FRONTDOOR_TRANSFER/UNCONDITIONAL_WORK_PASS_3fac855b.json). CS01 consumes the actual KX04 construction, not an additional research axiom. Native evidence of the parent does not certify CS01–CS07. The new unconditional root, once constructed, must have no explicit research proof arguments. Any temporary conditional receivers must display all remaining inputs. No separate perfect-set theorem availability in the pinned Lean foundation has been established.
