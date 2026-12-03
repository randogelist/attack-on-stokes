# Native compact GRH declaration audit

Lean 4.33.0 checked all 19,214 distinct names selected from the original compact GRH modules. 19,201 retained their names and declaration types. The other 13 are generated matchers whose types Lean checked under their new names. The compact package compiled all 794 local modules, including Main. The warm Lake check reported `All targets up-to-date (6400 jobs).`

The inventory covers declarations owned by `Lib.*`, `New.*`, `Statements` and `Main`, omitting names starting with `_private` or containing `._`. Multiple modules generated some of the same additional congruence names. The original 19,442 module/name records represent 19,214 distinct names. Compare the original `/var/tmp/priority-base-native-4a8238d/07-AHVRPNT-Assembly/source` with `/var/tmp/ahvr-tree-compact-reduction/compact-trial`.

## Reproduce

Run inside Leaner as `leaner-e-02`.

```sh
cd /var/tmp/ahvr-tree-compact-reduction
python3 verify-compact-audit.py
```

Append `--regenerate` to recreate the old declaration inventory and both diagnostic snapshots from the pinned original artifacts first. The replay writes three logs under `/var/tmp/ahvr-tree-compact-reduction/compact-receipt/`. Each subprocess verifies the retained native Lean artifacts on the specified side, using one compiler thread.

- `/var/tmp/ahvr-tree-compact-reduction/typesnap.py` records original declaration types and compares them with `Lean.Meta.isDefEq` under full transparency after aligning universe parameters. It also issues the five endpoint axiom queries.
- `/var/tmp/ahvr-tree-compact-reduction/adelic-stable.py` isolates the types of private proof auxiliaries referenced by the original generated equation `adelicSum.eq_1`. Rebuilding changed their compiler-assigned numbers. With those original proposition types given independent diagnostic names, the two equation types compare definitionally equal. Lean's kernel also accepts the new theorem at the original type with synchronous declaration checking. The generated recheck is `/var/tmp/ahvr-tree-compact-reduction/types-baseline/CheckAdelicData.lean`.
- `/var/tmp/ahvr-tree-compact-reduction/compact-matchers.py` compares the original and new types across every matcher pair below. The machine-readable pairs are in `/var/tmp/ahvr-tree-compact-reduction/compact-matcher-renames.tsv`.

## Generated matcher names

| Original name | Rebuilt name |
|---|---|
| `Gauge.formModulus_sq_le_of_heads.match_1_13` | `Gauge.formModulus_sq_le_of_heads.match_1_14` |
| `Gauge.formModulus_sq_le_of_heads.match_1_15` | `Gauge.formModulus_sq_le_of_heads.match_1_16` |
| `MixedModel.exists_section.match_1_48` | `MixedModel.exists_section.match_1_49` |
| `MixedModel.exists_section.match_1_50` | `MixedModel.exists_section.match_1_51` |
| `amitsur_charpoly_mem_of_span.match_1_1` | `amitsur_charpoly_mem_of_span.match_1_2` |
| `amitsur_charpoly_mem_of_span.match_1_3` | `amitsur_charpoly_mem_of_span.match_1_4` |
| `crysCocycles.finrank_eq.match_1_10` | `crysCocycles.finrank_eq.match_1_11` |
| `crysCocycles.finrank_eq.match_1_22` | `crysCocycles.finrank_eq.match_1_23` |
| `crysCocycles.finrank_eq.match_1_5` | `crysCocycles.finrank_eq.match_1_6` |
| `crysCocycles.finrank_eq.match_1_8` | `crysCocycles.finrank_eq.match_1_9` |
| `exists_isStickelbergerBound.match_1_33` | `exists_isStickelbergerBound.match_1_34` |
| `integral_tsum_block.match_1_9` | `integral_tsum_block.match_1_10` |
| `projSpace.mk_eq_mk_iff_cross_mul.match_1_7` | `projSpace.mk_eq_mk_iff_cross_mul.match_1_1` |

## Endpoint axioms

The native output for the rebuilt compact endpoints follows. The replay checks that there are five endpoint rows and that each reports this set.

```text
'LFunction_ne_zero_of_half_lt_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_eq_zero_re_of_isPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'riemannZeta_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
```
