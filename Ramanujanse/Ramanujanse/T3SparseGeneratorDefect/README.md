# T³ sparse generator defect · PreLean r1

Branch main at ed8b84c20d29afa796ac1242d1be38b6a0b5c097 in randogelist/attack-on-stokes.
The source targets the existing Ramanujanse package and its pinned Lean 4.33.0 dependencies.
The archive is relative to the repository root. It adds a new directory only. No package,
root imports, worker settings, or manifests are replaced.

## Entry points

* Ramanujanse.T3SparseGeneratorDefect.main imports the existing
  MethbokeAddon.EhrenfestObstruction.Root and the six modules under Spine.
* Ramanujanse.T3SparseGeneratorDefect.WorkCheck additionally imports
  Ramanujanse.Spine.TJTerminalClock for the unit-viscosity secant corollary.
* The companion T3_SparseGeneratorDefect_Standalone_r1.lean combines the six
  Mathlib modules. Its obstruction theorem takes an abstract implication.
  The project version applies the actual EHRENFEST_OBSTRUCTION declaration.
  The two editions define the same core names and are independent alternatives.

## Target in namespace T3SparseGeneratorDefect

The ambient state space H models mean-zero solenoidal H¹ on the unit torus.
X models H³ and embeds into H. The generator is intended to be the original
Fν(u) = νΔu − P((u·∇)u). There is no feedback term. The ordinary input
space of NSE_B stays unchanged. All probes arise from a countable dense
family of nonzero rational trigonometric polynomials, restricted to regular
seeds before the dilation Jv(x) = 2v(2x).

For q = Z² / ν³, Z = ‖∇u‖₂², and dV(x) = DV(x)[Fν(x)], the row loss is
the supremum of |1 + dV(Jb)/q(Jb)| over the seeds b. The defect is its
infimum over normalized C¹ functionals on H. Both extrema use extended
nonnegative reals. Only nonzero probes enter the quotient.

| Declaration | Conclusion |
| --- | --- |
| T3_SPARSE_DEFECT_LT_ONE | A defect below one implies regularity of all H data. |
| T3_SPARSE_GENERATOR_IFF_NSE_B | An exact common generator potential exists iff NSE_B holds. |
| T3_SPARSE_DEFECT_NSE_B | The defect equals zero iff NSE_B holds and equals one iff it fails. |
| T3_SPARSE_DEFECT_ATTAINED | The action on the global branch and the zero potential on the other branch attain the infimum. |
| SCB_SPARSE_DEFECT_ONE | StoppedCommutatorBound ν implies defect one and excludes any exact potential. |
| SCB_BAD_REGULAR_PROBE | For each V and each c > 0 some regular probe has dV > −c q. |
| SCB_NULL_PROBE_OBSTRUCTION | A null coordinate kernel additionally gives countability, regularity and null closure of the probes. |
| TERMINAL_SECANT_SPARSE_OBSTRUCTION | A positive terminal secant gap at unit viscosity gives the same obstruction. |

## Proof dependencies

1. Model defines H, X, the probes, the potential, the slopes and the defect.
   Dilation multiplies the enstrophy by 16, the rate by 256, and the directional
   derivative relative to its pullback by 4.
2. Minimax converts a row of loss r < 1 to a uniform decay margin 1 − r.
   It takes an approximate row directly from the infimum. No minimizer is assumed.
3. Geometry pulls the inequality back to the undilated set, then extends it
   to regular X points by density in X and continuity of F from X to H.
4. Flow proves that V(Ju(t)) + 64 c paid(t) is nonincreasing by the chain rule
   and mean value theorem. The endpoint limits give 64 c A(a) ≤ V(Ja).
5. Closure makes the regular set closed using only closed integer action sublevels.
   Openness, nonemptiness and connectedness give all of H. In reverse, the
   action balance and uniqueness of the right derivative give the generator identity.
6. Dichotomy proves both branches, attainment and failure of every positive decay
   margin when regularity fails. The native main module connects these implications
   to smooth data, pressure and velocity in the existing project.

## Analytical inputs still required

The Lean source is parameterized. The actual Sobolev realization is open.

* Model and Geometry require the actual operators, dilation laws, seed positivity,
  a dense countable family, correctness of the pass criterion, regularity of
  dilated probes, continuity in the indicated spaces and openness of the regular set.
* Forward requires regularity of zero, closed regular action sublevels, and regular
  trajectories with an initial trace, positive-time dynamics, decay and paid-action limit.
  The real-valued action is used on the regular domain only.
* NativeReadout requires a map from smooth data into H and a smooth velocity and
  pressure whenever that initial state is regular. SCB_SPARSE_DEFECT_ONE uses
  these forward assumptions and the native stopped bound. It needs no Recovery,
  SmoothRestart, or Gaussian law.
* Recovery adds C¹ action on the regular domain, zero normalization and the smooth
  right-time derivatives with the action balance. SmoothRestart adds a regular
  prefix ending at smooth data, gluing and lift of a global smooth flow into the
  regular domain. These support the reverse direction of the equivalences.
* Closure nullity separately uses a continuous coordinate L with L ∘ J = 0 and
  μ(ker L) = 0. No claim about every probability law follows from this hypothesis.

The bad probe may depend on both V and c. No maximizer of the row error is assumed.
No existence of SCB or of a terminal secant gap, converse to SCB, or unconditional
regularity or breakdown has been proved. The files are prepared source with static
checks only. Lean elaboration and kernel verification are pending.
