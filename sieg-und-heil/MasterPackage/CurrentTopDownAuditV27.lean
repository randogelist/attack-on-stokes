import MasterPackage.FrontierV19

set_option autoImplicit false

/-!
# Current MASTER_PACKAGE top-down audit V27

This audit follows the one-GP-master source path:

* explicit zero-line and one-point provider presentations;
* affine singular-series multiplicability;
* all six AHVR/canonical-GP ribs generated theoremically;
* one common GP formulation equivalent to the six AHVR sectors;
* genuine interpolating BKQR/Herglotz series.
-/

#check MasterPackage.GPMasterInputV27.allSectorHausdorffData
#check MasterPackage.GPMasterInputV27.MASTER_FORMULATION_GP_EXPLICIT
#check MasterPackage.GPMasterInputV27.MASTER_AHVR_IFF_EXPLICIT_GP
#check MasterPackage.GPMasterInputV27.sixSectorObligationsOfExplicitGP
#check MasterPackage.GPMasterInputV27.EXPLICIT_GP_OF_SIX_SECTORS
#check MasterPackage.GPMasterInputV27.EXPLICIT_GP_IFF_SIX_SECTORS

#check MasterPackage.PublicFrontdoorV27.MASTER_PACKAGE_ONE_GP_MASTER_PUBLIC_CONDITIONAL_CLOSURE_V27
#check MasterPackage.PublicFrontdoorV27.NATIVE_CAYLEY_MASTER_PACKAGE_ONE_GP_MASTER_PUBLIC_CONDITIONAL_CLOSURE_V27

#check MasterPackage.FrontierV19.MASTER_FRONTIER_V19_CLOSES_V27
#check MasterPackage.FrontierV19.NATIVE_CAYLEY_MASTER_FRONTIER_V19_CLOSES_V27

#print axioms MasterPackage.GPMasterInputV27.MASTER_AHVR_IFF_EXPLICIT_GP
#print axioms MasterPackage.GPMasterInputV27.sixSectorObligationsOfExplicitGP
#print axioms MasterPackage.GPMasterInputV27.EXPLICIT_GP_IFF_SIX_SECTORS

#print axioms MasterPackage.PublicFrontdoorV27.MASTER_PACKAGE_ONE_GP_MASTER_PUBLIC_CONDITIONAL_CLOSURE_V27
#print axioms MasterPackage.PublicFrontdoorV27.NATIVE_CAYLEY_MASTER_PACKAGE_ONE_GP_MASTER_PUBLIC_CONDITIONAL_CLOSURE_V27

#print axioms MasterPackage.FrontierV19.MASTER_FRONTIER_V19_CLOSES_V27
#print axioms MasterPackage.FrontierV19.NATIVE_CAYLEY_MASTER_FRONTIER_V19_CLOSES_V27
