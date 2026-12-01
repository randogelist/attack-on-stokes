# Remaining provenance recovery — after Batch 59

## Recovered

`!=!` C1 `equivalence_iff_obstruction_transfer` and C2 `Emperor.ANALYTICAL_EMPORER_IDENTITY` now have exact versioned Library source provenance and native root copies. See [the Library source register](LIBRARY_SOURCE_CUTOUTS.md).

## Remaining blockers: 3

The pinned AHVRPNT overlay at `03d04eadf1a3f54943ee2020a54492f552deaab7` imports an external installed base at `../../ahvr-4330-v1/project`. Its immutable Library archive contains the overlay but not these base sources:

- `AHVRAssembly.lean`
- `AHVRBuild.lean`
- `AHVRCharacter.lean`

GitHub exact searches returned no source hit. Library metadata records local mirror and compiled-module paths, but no immutable full-source archive or exact Git source revision was recovered. Search absence is not proof of nonexistence, so all three blockers remain explicit.

The remaining contract is exact: source repository or immutable versioned source object, exact revision/version, path, and full source readback. Compiled metadata, path names, reconstructed files, and cross-revision substitutes do not clear the queue.

[Machine-readable queue](PROVENANCE_RECOVERY.json) · [Current extraction status](CURRENT_EXTRACTION.md)
