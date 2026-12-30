import Mo152672.Main
import Mo152672.Spine.S00_NativeAnchors
import Mo152672.Spine.S01_CompactExhaustion
import Mo152672.Spine.S02_SmoothPlateauCutoff
import Mo152672.Spine.S03_PartialIterFold
import Mo152672.Spine.S04_WeakLocalization
import Mo152672.Spine.S04a_SmoothProductRule
import Mo152672.Spine.S04b_PartialIterSingle
import Mo152672.Spine.S04c_FirstOrderWeakProduct
import Mo152672.Spine.S04d_CutoffTestSupport
import Mo152672.Spine.S04e_LocalizedIntegrability
import Mo152672.Spine.S04f_BoundedSmoothCoefficient
import Mo152672.Spine.S04g_CutoffDerivativeLp
import Mo152672.Spine.S04h_InWkpLocIntegrability
import Mo152672.Spine.S04i_AutomaticCutoffInputs
import Mo152672.Spine.S04j_AutomaticFirstOrderInputs
import Mo152672.Spine.S04k_FirstOrderLocalization
import Mo152672.Spine.B2bA_OrderedWordLeibniz
import Mo152672.Spine.B2bB_SmoothDerivationAlgebra
import Mo152672.Spine.B2bC_PartialIterWordAdapter
import Mo152672.Spine.B2bD_SmoothMixedPartialCommute
import Mo152672.Spine.S05_GlobalMemLp
import Mo152672.Spine.S06_TranslationContinuity
import Mo152672.Spine.S07_StrongApproxIdentity
import Mo152672.Spine.S08_ConvolutionSmoothness
import Mo152672.Spine.S09_WeakDerivativeTransport
import Mo152672.Spine.S10_CommonScaleDiagonal

/-!
# mo-152672 package root

Precompile target for the frozen endpoint, native Mathlib anchors,
localization interfaces, finite-Lp translation continuity, shrinking bump
approximation, convolution smoothness, derivative-transport contract, and
finite common-scale/diagonal contracts. This is not a proof of the root theorem.
-/
