import LanglandsAssembly.NativeEndpoints

/-!
# Legacy native-endpoint import path backed by the native provider

This module preserves the former donor's public names and types by importing
their original native definitions. The copied source was byte-for-byte
identical to `LanglandsAssembly.NativeEndpoints` at
`8323dcc38c842d13876be6f601099d4c5e0164d6`.

There are no duplicate definitions or additional axioms here. Legacy consumers
and the native sharp-reconstruction package now refer to the same global
endpoint declarations, including `LanglandsAssembly.TestFunction`.
-/
