import TheEndOfRH.Endpoints
import TheEndOfRH.Endpoints.Master.V40

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

open Filter
open scoped Topology
open MasterPackage.NativeCayleyMinimalAX
open MasterPackage.ProviderFreeSingleHerglotzV40
open MasterPackage.GlobalOnePointDefectV39
open MasterPackage.IndependentGlobalZeroDefectEdges

/-- AX15: the constant one-point coordinate yields the literal sharp law. -/
theorem MASTER_V40_TO_SHARP_AHVRPNT (U : UniversalCompletedLFamily)
    (h : MASTER_CONJECTURE U) : SHARP_AHVRPNT := by
  let AX := NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  have hpack := (PROVIDER_FREE_PACKED_IFF_SINGLE_HERGLOTZ U AX).mpr h
  have h1 := hpack 1
  change Tendsto (fun _ : ℕ => globalSharpDefect) atTop (𝓝 (0 : ℝ)) at h1
  have hdefect : globalSharpDefect = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => globalSharpDefect)
        atTop (𝓝 globalSharpDefect)) h1
  exact LITERAL_AHVRPNT_IFF_ALL_TASKS.mpr
    (GLOBAL_SHARP_DEFECT_ZERO_IFF_ALL_TASKS.mp hdefect)

end TheEndOfRH
