# Zeta(7) direct cofinal integer certificate

Status: PREPARED_SOURCE; not yet native checked. Existing compiled
Zeta7DiscreteSeed source e7aaf55be2d9c3b2336467f06c6ba9269f20522c
is unchanged (native run 47603298659 / job 145936240172, worker 07,
exit 0). That receipt does not verify this new module.

## Exact finite certificate

For the actual selected numerator a_m, modulus p_m, and m, let
r_m=a_m mod p_m in [0,p_m). Define D_m=2*2^m.
The Boolean residueCheck tests p_m>0 and the two integer inequalities
    p_m <= D_m*r_m,
    p_m <= D_m*(p_m-r_m).
Equivalently D_m*min(r_m,p_m-r_m)>=p_m.
The quotient/remainder identity proves that these are equivalent to
    forall z in Z, |a_m/p_m-z| >= 1/D_m.
The finite checker itself is executable for explicit integer inputs.
Synthetic pass/fail examples do not assert anything about zeta(7).

The earlier fixed t=1 denominator-gap row gives a reduced fraction b/q
with 2<=q<=2^m: take the first index at which the denominator exceeds
one. Its predecessor is 1, so the gap inequality supplies the upper
bound. The exact cross-product condition gives |a_m/p_m-b/q|<=1/q^2.
Since b/q is reduced and q>=2, its distance to every integer is >=1/q.
Hence |a_m/p_m-z|>=1/q-1/q^2>=1/(2q)>=1/D_m. This proves that the
previous cofinal gap admission implies the simpler residue admission.

## Direct receiving theorem

Use the existing PhaseData 3 and its theorem
nearPrincipal_of_not_irrational. If the actual value is rational,
eventually |a_m/p_m-z_m|<=p_m^(-1/2) for some integer z_m.
At m>=1, p_m>(2^m)^12, so p_m^(-1/2)<(2^m)^(-6)<
1/(2*2^m). This contradicts every successful residue check in that tail.

Thus CofinalResidueCheck P (for every N, some m>=N passes residueCheck
on the SAME phase P) implies Irrational (oddZeta 3).
No prime-sum cancellation, Vaughan estimate, Mellin, Jensen or HVR
admission is needed by this direct implication. The generic theorem
takes PhaseData explicitly. The selected soft receiver uses the existing
phaseData axiom; its actual phase cannot be computed merely by invoking
the axiom.

Public capstones:
- RESIDUE_CHECK_IFF_LATTICE_SEPARATION
- fixedGap_to_residueCheck
- ZETA7_IRRATIONAL_OF_COFINAL_RESIDUE
- ZETA7_FIXED_SEED_COFINAL_CLOSURE
- ZETA7_SELECTED_RESIDUE_CLOSURE

## Mathematical limitation and next research target

Cofinality is not supplied by the existence of the finite checker or
a finite number of successful evaluations. In fact, there is an
on-paper converse for the simple residue criterion under PhaseData:
if it fails, then eventually dist(alpha_m,Z)<2^(-m-1).
Restrict to m=k^2. The phase error at epsilon=1/2 is less than
2^(-6k^2), so for some integers b_k,
    |k! zeta(7)-b_k| <= 2^(-k^2-1)+2^(-6k^2).
Call the right side e_k. For sufficiently large k the integer
b_(k+1)-(k+1)b_k has absolute value at most
(k+1)e_k+e_(k+1)<1. It is zero. Therefore b_k/k! is eventually
constant and converges to the actual zeta value, making it rational.
Consequently the simple cofinal residue criterion is equivalent
on paper to irrationality under PhaseData. The converse is not
formalized by this new source.

This exposes precisely what a successful infinite certificate would
have to prove; it does not prove that certificate. A genuinely
noncircular arithmetic lemma or certified infinite construction
is still needed. Do not mark the cofinal condition SOFTCLOSED by
mistaking a checked receiver or finite seed for an inhabitant.

Native candidate target:
+OddZetaConditional.Zeta7DirectCofinal:leanArts
No new assignment or request. No local Lean/Lake/kernel audit,
explicit hashing, goal change, or provider pin change.
