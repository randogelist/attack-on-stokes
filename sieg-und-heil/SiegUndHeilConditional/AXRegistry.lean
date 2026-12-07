import LanglandsAssembly.ATierableAxiomEndpoints

set_option autoImplicit false
noncomputable section

namespace SiegUndHeilConditional

open LanglandsAssembly

/-- Accepted A-Tierable background. -/
structure AXInputs where
  AX_ENDPOINT_BATCH :
    LanglandsAssembly.ATierableAxiomEndpoints.AxiomEndpointBatch

/-- Existing registered A-Tierable endpoint batch, with no new axiom. -/
def REGISTERED_AX_INPUTS : AXInputs where
  AX_ENDPOINT_BATCH := LanglandsAssembly.ATierableAxiomEndpoints.endpointBatch

#check SiegUndHeilConditional.REGISTERED_AX_INPUTS

end SiegUndHeilConditional
