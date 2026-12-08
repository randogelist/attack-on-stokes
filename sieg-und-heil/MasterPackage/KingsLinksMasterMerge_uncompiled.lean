import MasterPackage.ProviderFreeSingleHerglotzV40_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.KingsLinksMasterMerge

open LanglandsAssembly
open SectorIdentityMinimal
open ProviderFreeAtomicMasterV39
open ProviderFreeSingleHerglotzV40
open IndependentNormalizedHerglotzEdges
open NativeCayleyMinimalAX

/-! Prepared, uncompiled Li_14/Li_17 receiver.
Positive summable weights are ordinary mathematical binders.
For the exact King weights the loss is twice the paper TV norm.
Concrete King instantiation and spectral probe are separate formal work. -/

def linkTerm (w : ℕ → ℝ) (a : ℕ → ℕ → ℝ)
    (b : ℕ → ℝ) (r n : ℕ) : ℝ :=
  w n * |squash (a r n) - squash (b n)|

def linkLoss (w : ℕ → ℝ) (a : ℕ → ℕ → ℝ)
    (b : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑' n, linkTerm w a b r n

theorem linkTerm_nonneg (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r n : ℕ) :
    0 ≤ linkTerm w a b r n :=
  mul_nonneg (hw n).le (abs_nonneg _)

theorem linkTerm_le (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r n : ℕ) :
    linkTerm w a b r n ≤ 2 * w n := by
  have hd : |squash (a r n) - squash (b n)| ≤ 2 := by
    calc
      _ ≤ |squash (a r n) - 0| + |0 - squash (b n)| :=
        abs_sub_le _ _ _
      _ ≤ 2 := by
        rw [sub_zero, zero_sub, abs_neg]
        linarith [squash_abs_lt_one (a r n), squash_abs_lt_one (b n)]
  unfold linkTerm
  calc
    _ ≤ w n * 2 := mul_le_mul_of_nonneg_left hd (hw n).le
    _ = _ := mul_comm _ _

theorem linkTerm_summable (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (hs : Summable w) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r : ℕ) :
    Summable (fun n => linkTerm w a b r n) :=
  (hs.mul_left (2 : ℝ)).of_nonneg_of_le
    (fun n => linkTerm_nonneg w hw a b r n)
    (fun n => linkTerm_le w hw a b r n)

theorem linkTerm_le_loss (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (hs : Summable w) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r n : ℕ) :
    linkTerm w a b r n ≤ linkLoss w a b r := by
  classical
  simpa only [Finset.sum_singleton, linkLoss] using
    (linkTerm_summable w hw hs a b r).sum_le_tsum {n}
      (fun m _ => linkTerm_nonneg w hw a b r m)

theorem WEIGHTED_LOSS_ZERO_IFF_COORDINATES
    (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (hs : Summable w)
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) :
    Tendsto (linkLoss w a b) atTop (𝓝 (0 : ℝ)) ↔
      ∀ n, Tendsto (fun r : ℕ => a r n) atTop (𝓝 (b n)) := by
  constructor
  · intro h n
    apply (TENDSTO_SQUASH_IFF (fun r : ℕ => a r n) (b n)).mp
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiv :
        Tendsto (fun r : ℕ => linkLoss w a b r / w n)
          atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_div] using h.div_const (w n)
    refine squeeze_zero (fun r => norm_nonneg _) (fun r => ?_) hdiv
    rw [Real.norm_eq_abs]
    apply (le_div_iff₀ (hw n)).2
    simpa only [linkTerm, mul_comm] using linkTerm_le_loss w hw hs a b r n
  · intro h
    have ht :
        Tendsto (fun r : ℕ => ∑' n, linkTerm w a b r n)
          atTop (𝓝 (∑' _n : ℕ, (0 : ℝ))) := by
      apply tendsto_tsum_of_dominated_convergence
        (bound := fun n => 2 * w n) (hs.mul_left (2 : ℝ))
      · intro n
        have hsq :=
          (TENDSTO_SQUASH_IFF (fun r : ℕ => a r n) (b n)).mpr (h n)
        have hzero :
            Tendsto (fun r : ℕ => squash (a r n) - squash (b n))
              atTop (𝓝 (0 : ℝ)) := by
          simpa only [sub_self] using hsq.sub tendsto_const_nhds
        have ha : Tendsto (fun r : ℕ => |squash (a r n) - squash (b n)|)
            atTop (𝓝 (0 : ℝ)) := by
          simpa only [abs_zero] using hzero.abs
        simpa only [linkTerm, mul_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => w n)
            atTop (𝓝 (w n))).mul ha
      · exact Eventually.of_forall (fun r n => by
          rw [Real.norm_eq_abs, abs_of_nonneg (linkTerm_nonneg w hw a b r n)]
          exact linkTerm_le w hw a b r n)
    simpa only [linkLoss, tsum_zero] using ht

def KINGS_LINKS_MASTER_WEIGHTED_LOSS
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (w : ℕ → ℝ) : Prop :=
  Tendsto (linkLoss w (packedMoment U AX) (packedTarget U AX))
    atTop (𝓝 (0 : ℝ))

theorem KINGS_LINKS_MASTER_WEIGHTED_LOSS_IFF
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (hs : Summable w) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      KINGS_LINKS_MASTER_WEIGHTED_LOSS U AX w := by
  exact (MASTER_AHVR_IFF_PROVIDER_FREE_GP_FOUR U AX).trans
    ((PROVIDER_FREE_GP_FOUR_IFF_PACKED U AX).trans
      (WEIGHTED_LOSS_ZERO_IFF_COORDINATES w hw hs
        (packedMoment U AX) (packedTarget U AX)).symm)

theorem NATIVE_CAYLEY_KINGS_LINKS_MASTER_CLOSURE
    (U : UniversalCompletedLFamily)
    (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (hs : Summable w)
    (h : KINGS_LINKS_MASTER_WEIGHTED_LOSS
      U NATIVE_CAYLEY_MINIMAL_AX_INPUTS w) :
    MASTER_PACKAGE_MINIMAL_AX U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
      (providerFreeAtomicRepresentations U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) ∧
        SectorIdentity.CHALLENGERS U := by
  apply NATIVE_CAYLEY_PROVIDER_FREE_ATOMIC_CLOSURE_V39 U
  exact (MASTER_AHVR_IFF_PROVIDER_FREE_GP_FOUR
    U NATIVE_CAYLEY_MINIMAL_AX_INPUTS).mp
      ((KINGS_LINKS_MASTER_WEIGHTED_LOSS_IFF
        U NATIVE_CAYLEY_MINIMAL_AX_INPUTS w hw hs).mpr h)

end MasterPackage.KingsLinksMasterMerge
