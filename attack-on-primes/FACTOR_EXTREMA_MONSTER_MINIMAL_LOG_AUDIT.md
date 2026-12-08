# FACTOR-EXTREMA MONSTER — MINIMAL LOG-SUFFICIENCY AUDIT

Branch: `main`  
Target: `A-Tier`  
Public declaration: `FactorExtrema.Monster.MONSTER_THEOREM`  
Request: `monster-public-root-minimal-5e76ead1-e01-r1`  
Classification: `STATIC_LOG_AUDIT_NOT_NATIVE_VERIFICATION`

## 1. Native diagnostics boundary

The installed native diagnostics reader returns a bounded tail of
`compiler.log`. The corresponding Test source fixes:

```python
MAX_LOG = 64 * 1024
```

and reports both the tail offset and the total size observed at read time.
Consequently, a work-check that emits a large declaration and axiom transcript
could finish successfully while an early required line falls outside the
returned tail. Every evidence reader therefore rejects a missing declaration or
axiom line rather than inferring success.

## 2. Minimal work-check output

The preferred module contains only one theorem application and two output
commands:

```lean
example {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n :=
  MONSTER_THEOREM hn

#check @FactorExtrema.Monster.MONSTER_THEOREM
#print axioms FactorExtrema.Monster.MONSTER_THEOREM
```

It does not print component structures, intermediate gate proofs, canonical
wrappers, or terminal packages.

Therefore the required evidence surface is exactly:

```text
one public declaration readout
one transitive public axiom readout
```

## 3. Position in the build output

The requested Lake target is the final module:

```text
FactorExtremaMonsterConcrete.PublicRootWorkCheck
```

Its imported project modules are dependencies. The target module is elaborated
after those imports are available, and its `#check` / `#print axioms` commands
belong to that final module. Apart from the short Lake completion summary, the
required output is therefore expected at the end of the compiler transcript.

This is a build-order inference, not a native observation. The reader remains
fail-closed: if either line is absent from the returned tail, it classifies the
result as evidence-review-required rather than a pass.

## 4. Why one axiom readout is sufficient

`#print axioms FactorExtrema.Monster.MONSTER_THEOREM` reports the axioms used by
the complete theorem proof term, including transitive dependencies. It is not
limited to the final one-line wrapper body.

Component-level axiom readouts remain useful diagnostics, but they are not
logically additional requirements for the exact public declaration once its
own complete transitive axiom readout is present and accepted.

## 5. Reader policy

The pinned minimal reader requires all of:

```text
exact request/source/package/target/slot/runner binding
FINISHED
exit code 0
public declaration line present
public transitive axiom line present
no sorryAx
no project research axiom
no axiom outside the reviewed set
```

The provisional reviewed set is:

```text
propext
Classical.choice
Quot.sound
```

The reader records the log-tail offset and total size. It does not interpret a
nonzero offset as a pass; the required lines must still be visible.

## 6. Conclusion

The minimal target materially reduces bounded-tail risk compared with the
larger work-checks. No further reduction is possible while retaining both an
arbitrary theorem application and a transitive axiom readout.

This audit does not establish that the request has run or passed. Native state,
exit code, declaration output, and axiom output remain `UNKNOWN` until an exact
request-bound diagnostics record is read.
