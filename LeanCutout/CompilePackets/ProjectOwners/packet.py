#!/usr/bin/env python3
"""List, plan and stage the project-owner checks in their pinned source contexts."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from source_packet import SourcePacket

packet = SourcePacket(
    HERE,
    package_prefix="ProjectOwner",
    source_library="ProjectOwnerSources",
    check_library="ProjectOwners",
    mixed_contexts_error="Choose declarations from a single upstream project for each staged workspace.",
    description=__doc__,
)
make_plan = packet.make_plan
lakefile = packet.lakefile
main = packet.main

if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as exc:
        sys.exit(str(exc))
