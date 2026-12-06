import LanglandsAssembly.GrandRHHVRPacketCellReadout

/-!
# Legacy donor path sharing the native project declarations

The native provider declares the same HVRPacket, hvrPacketVariation, and HVRPacketSubexponential definitions. No mixed packet, cell identification, or subexponential-growth inhabitant is supplied here.

This forwarding path prevents duplicate global declarations when the odd-zeta
and Langlands project chains are imported together. It adds no axiom and does
not change the evidence classification of any existing external endpoint.
Inspected source: 53305836bc92a68b2f8bb0c1341a8a2545462ce8.
-/
