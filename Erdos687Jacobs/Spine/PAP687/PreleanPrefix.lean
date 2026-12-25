/-!
PAP-687 prelean prefix.

This file collects only the direct sparse-Ramanujan critical
spine. Optional character/fiber modules are intentionally omitted.
It is an import prefix, not the package main and not a compilation
or proof certificate.
-/

import Spine.PAP687.PrimeRamanujanIncidence
import Spine.PAP687.PrimePairRamanujanGram
import Spine.PAP687.PrimeOccupancyAdapter
import Spine.PAP687.SemiprimeCRTAdapter
import Spine.PAP687.SemiprimeCRTNative
import Spine.PAP687.NativeSemiprimeGram
import Spine.PAP687.SparseAdjointOperator
import Spine.PAP687.SparseAdjointGram
import Spine.PAP687.SignedRamanujanGram
import Spine.PAP687.SignedGramOccupancy
import Spine.PAP687.CenteredOccupancyExpansion
import Spine.PAP687.CenteredOccupancyBudget
import Spine.PAP687.RamanujanLocalGram
import Spine.PAP687.RestrictedRamanujanGram
import Spine.PAP687.FullCRTMainGram
import Spine.PAP687.RestrictedGramMainAdapter
import Spine.PAP687.NormalizedIncidenceGram
import Spine.PAP687.SquarefreeCRTAttachment
import Spine.PAP687.RestrictedGramQuadratic
import Spine.PAP687.RoughGramOperator
import Spine.PAP687.SparseSelectorThreshold
import Spine.PAP687.GramBudget
import Spine.PAP687.FinalMargin
import Spine.PAP687.DepthMarginBridge

/-!
Critical endpoint to attach next:
the operator norm of the rough-number CRT Gram discrepancy,
uniformly over adversarial centers and sparse signed selectors,
with the corrected D177 threshold
  ||T* g||₂ < (1-H) * sqrt(N).

The imported modules currently provide finite definitions and
receivers. They do not prove this arithmetic estimate.
-/