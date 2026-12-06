import LanglandsAssembly.ATierableAxiomEndpoints

/-!
# Legacy odd-zeta registry backed by the native project registry

The selected five aliases and five axiom inhabitants retain their original
fully qualified names through the native provider. They remain explicitly
assumed project inputs. This module adds no duplicate declaration or axiom.

The odd-zeta batch below is retained because it is a legacy public definition
specific to this donor path. It projects the same five native inhabitants.
Inspected native and legacy source: 53305836bc92a68b2f8bb0c1341a8a2545462ce8.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.ATierableAxiomEndpoints

def oddZetaNativeEndpointBatch : NativeEndpointBatch where
  qqrh := qqrhEndpoint
  hvrBernstein := hvrBernsteinEndpoint
  hvrResolvent := hvrResolventEndpoint
  principalAHVR := principalAHVREndpoint
  principalAHVRPNT := principalAHVRPNTEndpoint

end LanglandsAssembly.ATierableAxiomEndpoints
