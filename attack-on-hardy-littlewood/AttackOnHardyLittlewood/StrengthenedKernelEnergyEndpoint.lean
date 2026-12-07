/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedHilbertSchmidtEndpoint
import AttackOnHardyLittlewood.StrengthenedKernelEnergyFrontier

/-!
# Endpoints from the kernel-energy frontier

The only blockwise WX estimate at this layer is centered off-diagonal kernel
energy decay.  Kernel realization, diagonal energy, Hilbert--Schmidt control,
rank, trace domination, and tail summability are reconstructed by the two
interfaces below it.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the kernel-energy work packet. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_KERNEL_ENERGY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedKernelEnergyFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX : interface.AX_AHVRPNT)
    (hWork : StrengthenedKernelEnergyPairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_HILBERT_SCHMIDT
    statements spine interface.toHilbertSchmidtFrontierInterface pair
    admission hAX
    (interface.pairWorkInputsToHilbertSchmidt pair hAX hWork)

/-- Pointwise prime-pair closure for every registered kernel-energy packet. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_KERNEL_ENERGY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedKernelEnergyFrontierInterface statements)
    (hAX : interface.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedKernelEnergyPairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_HILBERT_SCHMIDT
    statements spine interface.toHilbertSchmidtFrontierInterface hAX registry
    hAdmissions
    (interface.allHilbertSchmidtWorkInputsOfKernelEnergy hAX registry hWork)

/-- Finite-family closure from the kernel-energy frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_KERNEL_ENERGY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedKernelEnergyFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX : interface.AX_AHVRPNT)
    (hWork : AllStrengthenedKernelEnergyPairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_HILBERT_SCHMIDT
    statements spine interface.toHilbertSchmidtFrontierInterface registry
    hAdmissions hAX
    (interface.allHilbertSchmidtWorkInputsOfKernelEnergy hAX registry hWork)

/-- Two-family density comparison from kernel-energy work packets. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_KERNEL_ENERGY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedKernelEnergyFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX : interface.AX_AHVRPNT)
    (hFirst : StrengthenedKernelEnergyPairWorkInputs interface first)
    (hSecond : StrengthenedKernelEnergyPairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_HILBERT_SCHMIDT
    statements spine interface.toHilbertSchmidtFrontierInterface first second
    firstAdmission secondAdmission hAX
    (interface.pairWorkInputsToHilbertSchmidt first hAX hFirst)
    (interface.pairWorkInputsToHilbertSchmidt second hAX hSecond)

end AttackOnHardyLittlewood
