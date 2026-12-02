# Bridge anchor checks

Five selectors check declarations from the two pinned source trees in Batch 73. The [endpoint register](endpoints.json) records the qualified names and original source lines.

| Context | Selectors | Lean toolchain | Source compilation options |
| --- | --- | --- | --- |
| Methboke | BA01–BA02 | 4.33.0 | Upstream material package defaults |
| Euler | BA03–BA05 | 4.34.0-rc2 | `autoImplicit = false` and `warningAsError = true` on Euler source modules |

Run the packet tool from a checkout containing the native Batch 73 sources. It links the exact registered paths into a fresh Lake workspace, so several selectors in a context can use the same local build outputs. A context name selects all its checks. BA03 and BA04 share the same 28-module cone.

```sh
python3 LeanCutout/CompilePackets/BridgeAnchors/packet.py list
python3 LeanCutout/CompilePackets/BridgeAnchors/packet.py plan BA01
python3 LeanCutout/CompilePackets/BridgeAnchors/packet.py stage BA03 BA04 /tmp/euler-product-checks
python3 LeanCutout/CompilePackets/BridgeAnchors/packet.py stage Methboke /tmp/methboke-bridge-checks
```

On an authorized build host, bind each workspace to its matching dependency cache. The default `lake build` requests all staged checks. A single target such as `lake build +BridgeAnchors.BA03.Check` uses that selector's dependencies. Both foundations retain the complete upstream dependency lock. The Euler lock includes Comparator. Package naming and the fixed-toolchain flag are adapted for the staged root.

[Methboke package configuration](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/lakefile.lean) · [Euler package configuration](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/lakefile.toml)
