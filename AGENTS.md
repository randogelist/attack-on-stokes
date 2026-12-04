# Repository agent contract

Read `README.md` and `PROJECT_GOAL.txt` before changing project source. Read
`CI_WORKFLOW.md` and `ci/workflow.json` only when execution, compilation, or
worker evidence is in scope. Native-import work additionally reads
`endpoints/native-imports/README.md`.

- The project goal changes only through an explicit **Change** command.
- Static inspection and source preparation are allowed. Do not run Lean, Lake,
  kernel audits, or hashing in the assistant workspace.
- Compilation requires an explicit user assignment to a native E: WSL-Leaner
  worker. Inspection authority is not compilation authority.
- Publish requested repository changes only to the existing remote `main`.
  Do not create or remove remote topic branches implicitly.
- Preserve the distinctions between prepared source, native work pass, final
  certification, database admission, and published binary evidence.
- Historical paths and receipts remain scoped to their exact source revisions;
  they do not verify current consolidated files.
