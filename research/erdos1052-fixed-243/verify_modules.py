"""Recheck the submitted fixed-243 implication as four Lean modules."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


def extract(source):
    modules = {}
    rest = source
    for name, imports in [
        ("Fixed243Search", "import Mathlib.Data.Nat.Log\nimport Mathlib.Tactic"),
        ("Fixed243Split", "import Fixed243Search"),
        ("Fixed243Numeric", "import Fixed243Split"),
    ]:
        pattern = rf"^namespace {name}\n.*?^end {name}$"
        found = list(re.finditer(pattern, rest, flags=re.MULTILINE | re.DOTALL))
        if len(found) != 1:
            raise ValueError(f"Expected exactly one namespace {name}")
        m = found[0]
        modules[name] = imports + "\n" + m.group() + "\n"
        rest = rest[:m.start()] + rest[m.end():]
    parent, body = rest.split("\n", 1)
    if not parent.startswith("import OMAReductions."):
        raise ValueError("Expected the assigned reduction as the first import")
    modules["Fixed243Rejoined"] = parent + "\nimport Fixed243Numeric\n" + body + "\n#print axioms OMA.solution\n"
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path)
    parser.add_argument("formal_conjectures", type=Path, help="Pinned checkout with the assigned parent built")
    args = parser.parse_args()
    checkout = args.formal_conjectures.resolve()
    modules = extract(args.submission.read_text())
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=checkout, text=True).strip()
    search_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=checkout, text=True).strip()
    libraries = [str((checkout / p).resolve()) for p in search_path.split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="fixed243-") as tmp:
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([tmp]+libraries)}
        for name, source in modules.items():
            print("Checking", name, flush=True)
            (Path(tmp) / (name+".lean")).write_text(source)
            subprocess.run([lean, "-j1", "-R", ".", "-o", name+".olean", name+".lean"],
                           cwd=tmp, env=env, check=True)


if __name__ == "__main__":
    main()
