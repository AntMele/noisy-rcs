"""Check source coverage and the identity of the PDF before invoking Lean."""

from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
src = ROOT / "NoisyRCS"
files = sorted(src.rglob("*.lean"))
entry = ROOT / "NoisyRCS.lean"
expected = {".".join(p.relative_to(ROOT).with_suffix("").parts) for p in files}
imports = set(re.findall(r"^import (NoisyRCS\.[\w.]+)$", entry.read_text(), re.M))
if not expected or expected != imports:
    sys.exit(f"Entry point and files disagree: {expected ^ imports}")
for path in [entry, *files]:
    for i, line in enumerate(path.read_text().splitlines(), 1):
        if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac)\b", line):
            sys.exit(f"Review {path.name} line {i}: {line}")
digest = sha256((ROOT / "paper/Logarithmic-Effective-Depth.pdf").read_bytes()).hexdigest()
if digest != "3aa13466dffe42165206cf8262aed022f73a958d121ba8c930d9735b4faa1ea7":
    sys.exit("Paper differs from the December 18, 2026 manuscript")
print(f"Verified the PDF digest and the import list for {len(files)} modules.")
