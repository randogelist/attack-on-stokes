"""Compare the literal actions in M149.Core with the shared M149 CSV."""

import csv
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
HEADER = ["state", "write_0", "move_0", "next_0", "write_1", "move_1", "next_1"]
ACTION = r"\((true|false), (true|false), ([0-9]+)\)"
ROW = re.compile(rf"  \| ([0-9]+) => if b then {ACTION} else {ACTION}")


def action(write, right, state):
    if not 0 <= int(state) <= 149:
        raise ValueError(f"Unknown next state {state}")
    return [
        "1" if write == "true" else "0",
        "R" if right == "true" else "L",
        "H" if state == "149" else state,
    ]


def main():
    source = (ROOT / "M149/Core.lean").read_text(encoding="utf-8-sig")
    start = "def δ (q : Nat) (b : Bool) : Act :=\n  match q with\n"
    end = "  | _ => (b, true, 149)\n"
    if source.count(start) != 1 or source.count(end) != 1:
        raise ValueError("Cannot identify the transition table")
    rows = source.split(start)[1].split(end)[0].splitlines()
    with (ROOT.parent / "Dirichlet_GRH_149.csv").open(
        encoding="utf-8-sig", newline=""
    ) as stream:
        data = list(csv.reader(stream))
    if len(rows) != 149 or len(data) != 150 or data[0] != HEADER:
        raise ValueError("Expected 149 working states and the M149 CSV header")
    for state, line in enumerate(rows):
        match = ROW.fullmatch(line)
        if not match or match[1] != str(state):
            raise ValueError(f"Unexpected Lean row for state {state}")
        # The true branch reads one, but the CSV lists zero first.
        args = match.groups()
        actual = [args[0]] + action(*args[4:]) + action(*args[1:4])
        if actual != data[state + 1]:
            raise ValueError(f"Lean and CSV disagree at state {state}")
    print("All 149 rows and 298 actions match the shared CSV.")


if __name__ == "__main__":
    main()
