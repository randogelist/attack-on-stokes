import LanglandsAssembly.AHVRPNTFixedTailPrincipalErrorL1
import LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelIdentity

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailL1BlockIdentity

open Finset
open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedResponseL1
open AHVRPNTFixedTailPrincipalErrorL1

/-!
# L1 block identity for fixed responses

All terms of the exact one-step arithmetic identity now live in the same
compact-height L1 space. The successor indexing is aligned so that

  fixedResponseL1 n  corresponds to cutoff n+1,
  boundaryL1 n       corresponds to cutoff n+1,
  principalErrorL1 n corresponds to cell n+1.

Hence the one-step relation is

  F_{n+1} - F_n
    = - boundaryWeight(b,n) * (B_{n+1}-B_n) + E_n,

and finite summation gives

  F_{m+N} - F_m = -boundaryAbelBlock(m,N) + sum E_{m+i}.

No estimate is used in this module.
-/

/-- One-step L1 identity. -/
theorem FIXED_RESPONSE_L1_INCREMENT_IDENTITY
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (hb : 0 < b) (n : ℕ) :
    fixedResponseL1 χ T b hb (n + 1) -
        fixedResponseL1 χ T b hb n =
      -(boundaryWeight b n) •
          (boundaryL1 χ T (n + 1) -
            boundaryL1 χ T n) +
        principalErrorL1 χ T b hb n := by
  rw [Lp.ext_iff]
  filter_upwards
    [(fixedResponseIntegrable χ T b hb (n + 1)).coeFn_toL1,
     (fixedResponseIntegrable χ T b hb n).coeFn_toL1,
     (boundaryIntegrable χ T (n + 1)).coeFn_toL1,
     (boundaryIntegrable χ T n).coeFn_toL1,
     (principalErrorIntegrable χ T b hb n).coeFn_toL1]
    with t hF2 hF1 hB2 hB1 hE
  have hpoint :
      fixedResponse χ (n + 2) b t -
          fixedResponse χ (n + 1) b t =
        -(boundaryWeight b n) *
            (boundarySum χ (n + 2) t -
              boundarySum χ (n + 1) t) +
          principalErrorTerm χ b n t := by
    unfold principalErrorTerm boundaryWeight
    ring
  simpa only [fixedResponseL1, boundaryL1, principalErrorL1,
    Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hF2, hF1, hB2, hB1, hE] using hpoint

/-- Finite block of principal error vectors. -/
def principalErrorBlock
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (hb : 0 < b)
    (m N : ℕ) :
    ℝ →₁[volume.restrict (Icc (-T) T)] ℝ :=
  ∑ i ∈ range N, principalErrorL1 χ T b hb (m + i)

/-- Exact telescoped L1 identity. -/
theorem FIXED_RESPONSE_L1_BLOCK_IDENTITY
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (hb : 0 < b)
    (m N : ℕ) :
    fixedResponseL1 χ T b hb (m + N) -
        fixedResponseL1 χ T b hb m =
      -boundaryAbelBlock χ T b m N +
        principalErrorBlock χ T b hb m N := by
  induction N with
  | zero =>
      simp [boundaryAbelBlock, weightedIncrementBlock,
        principalErrorBlock]
  | succ N ih =>
      rw [Nat.add_succ]
      have hstep :=
        FIXED_RESPONSE_L1_INCREMENT_IDENTITY
          χ T b hb (m + N)
      rw [show
        fixedResponseL1 χ T b hb (m + N + 1) -
            fixedResponseL1 χ T b hb m =
          (fixedResponseL1 χ T b hb (m + N + 1) -
            fixedResponseL1 χ T b hb (m + N)) +
          (fixedResponseL1 χ T b hb (m + N) -
            fixedResponseL1 χ T b hb m) by abel,
        hstep, ih]
      unfold boundaryAbelBlock weightedIncrementBlock
      unfold principalErrorBlock
      rw [sum_range_succ, sum_range_succ]
      simp only [Nat.add_assoc]
      abel

end AHVRPNTFixedTailL1BlockIdentity
end LanglandsAssembly
