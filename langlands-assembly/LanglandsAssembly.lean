import LanglandsAssembly.NativeImports

/-!
# Langlands Assembly — strict default surface

The default package aggregate now exports only the parameterized native-import
interfaces.  Every nonstandard bridge package and every RH-level proof remains
an explicit theorem argument, and selected Soft-A wrappers are not imported
transitively.

Strict downstream import:

```lean
import LanglandsAssembly
```

is therefore equivalent to importing:

```lean
import LanglandsAssembly.NativeImports
```

Historical selected wrappers and audit surfaces remain available explicitly:

```lean
import LanglandsAssembly.LegacySoftATier
import LanglandsAssembly.FullAudit
```

Compiled source-free mirror checks are scoped to exact source revisions and do
not turn an explicit premise into an unconditional theorem.  Final
certification, database admission, and published binary supply remain separate.
-/
