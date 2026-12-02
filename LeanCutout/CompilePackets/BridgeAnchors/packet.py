#!/usr/bin/env python3
"""List, plan and stage the Batch 73 bridge-anchor checks at their native foundations."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from source_packet import SourcePacket

packet = SourcePacket(
    HERE,
    package_prefix="BridgeAnchor",
    source_library="BridgeSources",
    check_library="BridgeAnchors",
    mixed_contexts_error="Methboke and Euler require separate workspaces and dependency caches.",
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
