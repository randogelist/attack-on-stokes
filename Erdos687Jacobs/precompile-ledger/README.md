# Erdős 687 — generic first-removal ledger precompile

Donor: `sieg-und-heil/MasterPackage/SieveLedgerEdges_uncompiled.lean`.
This harness extracts the exact nested-survivor conservation pattern into
a generic finite-set theorem, removing the donor's affine-form dependencies.

Native declarations:
- `Erdos687FirstRemoval.removal`
- `Erdos687FirstRemoval.removal_subset`
- `Erdos687FirstRemoval.ledger_conservation`

The ledger theorem states that final survivors plus all disjoint first-removal
charges equal the initial population. It is an exact finite identity; it
does not bound any removal class and does not establish D12's uniform
survivor-conditioned occupancy estimate.

Toolchain: Lean 4.33.0.
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d.
The target library is `FirstRemovalLedger`.

No local Lean/Lake/kernel execution was performed. A native worker build
is required before this operator is treated as compiled.
