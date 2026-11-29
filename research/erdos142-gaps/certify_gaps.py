"""Certify gap restrictions for five-term progression-free sets on 117 sites."""
import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "erdos142-periodic"))
from periodic_search import Formula, progression_rows
from prefix_counts import prefix_formula
from left_patterns import left_formula


def cases(gap, weight, caps):
    # Reflection exchanges the two surviving intervals.
    first_left = 2 if weight == 69 else 0
    for left in range(first_left, (117 - gap) // 2 + 1):
        right = 117 - gap - left
        for quota in range(max(0, weight - caps[right]), caps[left] + 1):
            yield left, quota


def formula(gap, weight, left, quota, caps):
    zeros = set(range(left, left + gap))
    ones = {0, 1, 115, 116} if weight == 69 else set()
    f = Formula(117)
    for i in sorted(zeros):
        f.add(-i - 1)
    for i in sorted(ones):
        f.add(i + 1)
    for row in progression_rows(117, 5):
        if not zeros.intersection(row):
            f.add(*[-i - 1 for i in row if i not in ones])

    def at_least(sites, wanted):
        # The number of empty sites is at most len(sites) - wanted.
        f.at_most([(-i - 1, 1) for i in sites if i not in ones], len(sites) - wanted)

    for lo, hi, wanted in ((0, left, quota), (left + gap, 117, weight - quota)):
        sites = list(range(lo, hi))
        at_least(sites, wanted)
        for trim in range(1, len(sites)):
            if trim > 1 and caps[trim] == caps[trim - 1] + 1:
                continue
            if min(trim, len(sites) - trim) < 3:
                continue
            at_least(sites[trim:], wanted - caps[trim])
            at_least(sites[:-trim], wanted - caps[trim])
    return f


def read_table(path):
    caps = dict(tuple(map(int, line.split())) for line in path.read_text().splitlines() if line.strip())
    caps[0] = 0
    if any(i not in caps for i in range(116)) or caps[115] != 67:
        raise ValueError("The run requires r5(n) through n=115.")
    return caps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weight", type=int, choices=[68, 69])
    parser.add_argument("gap", type=int, choices=range(2, 116))
    parser.add_argument("table", type=Path)
    parser.add_argument("solver", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("workdir", type=Path)
    parser.add_argument("--seconds", type=int, default=120)
    parser.add_argument("--manifest", type=Path, help="Select each case's recorded encoding and verify its input hash.")
    args = parser.parse_args()
    caps = read_table(args.table)
    folder = args.workdir / f"weight-{args.weight}-gap-{args.gap}"
    folder.mkdir(parents=True, exist_ok=True)
    cnf, proof = folder / "case.cnf", folder / "case.lrat"
    log = folder / "checked.jsonl"
    checked = {}
    if log.exists():
        for line in log.read_text().splitlines():
            item = json.loads(line)
            checked[item["left"], item["target"]] = item["sha256"]
    needed = set(cases(args.gap, args.weight, caps))
    expected = {}
    if args.manifest:
        for line in args.manifest.read_text().splitlines():
            row = json.loads(line)
            key = row["left"], row["target"]
            if key in expected or row["gap"] != args.gap or row.get("weight", args.weight) != args.weight:
                raise ValueError("Invalid manifest case.")
            expected[key] = row
        if set(expected) != needed:
            raise ValueError("Manifest case coverage mismatch.")
    misses = []
    for left, quota in sorted(needed):
        record = expected.get((left, quota), {})
        encoding = record.get("encoding", "quota")
        if encoding in ("left", "flanked"):
            encoded = left_formula(args.gap, args.weight, left, quota, caps, flanked=encoding == "flanked")
        else:
            encoder = {"quota": formula, "prefix": prefix_formula}[encoding]
            encoded = encoder(args.gap, args.weight, left, quota, caps)
        data = encoded.dimacs().encode()
        digest = hashlib.sha256(data).hexdigest()
        if record and record["sha256"] != digest:
            raise ValueError(f"Manifest hash mismatch for {left}, {quota}.")
        if (left, quota) in checked:
            if checked[left, quota] != digest:
                raise ValueError(f"Input hash changed for {left}, {quota}.")
            continue
        cnf.write_bytes(data)
        result = subprocess.run([args.solver.resolve(), "-q", "--lrat", "-t",
                                 str(args.seconds), cnf, proof], capture_output=True)
        if result.returncode == 10:
            points = {int(x) - 1 for line in result.stdout.decode().splitlines() if line.startswith("v ")
                      for x in line[2:].split() if 0 < int(x) <= 117}
            assert len(points) >= args.weight
            assert not points.intersection(range(left, left + args.gap))
            assert not any(set(row) <= points for row in progression_rows(117, 5))
            print("Witness", sorted(points))
            return
        if result.returncode != 20:
            misses.append((left, quota))
            continue
        subprocess.run([args.checker.resolve(), cnf, proof], check=True, stdout=subprocess.DEVNULL)
        item = dict(gap=args.gap, left=left, target=quota, sha256=digest, bytes=proof.stat().st_size)
        with log.open("a") as output:
            output.write(json.dumps(item) + "\n")
        checked[left, quota] = digest
        print("Verified", left, quota, flush=True)
    if misses:
        raise SystemExit(f"Unresolved cases: {misses}")
    if set(checked) != needed:
        raise ValueError("Case coverage mismatch.")
    print(f"Checked all {len(needed)} cases.")


if __name__ == "__main__":
    main()
