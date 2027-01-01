"""Check manuscript revision and references after running latexmk and lake build."""

from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def check_paper(tex: Path) -> None:
    blueprint = (ROOT / "docs/Blueprint.md").read_text()
    index = (ROOT / "docs/Equations.md").read_text()
    source = tex.read_bytes()
    digest = sha256(source).hexdigest()
    if f"SHA-256 `{digest}`" not in blueprint:
        sys.exit(f"Manuscript revision differs from the blueprint. Found SHA-256 {digest}")

    rows = re.findall(r"^\| \((\d+)\) \| `(eqn:\w+)` \| (.+) \|$", index, re.M)
    if [int(n) for n, _, _ in rows] != list(range(1, 51)):
        sys.exit("Expected equations (1) through (50) in order.")
    results = re.findall(
        r"\*\*(?:Theorem|Lemma|Proposition) (\d+) \(`((?:thm|lem|prop):\w+)`\)",
        blueprint,
    )
    # Main results use section headings in the blueprint.
    results.extend(re.findall(r"^## .*?Theorem (\d+) \(`(thm:\w+)`\)", blueprint, re.M))
    if sorted(int(n) for n, _ in results) != list(range(1, 11)):
        sys.exit("Expected ten numbered results in the blueprint.")
    expected = sorted(results + [(n, label) for n, label, _ in rows])
    aux = tex.with_suffix(".aux").read_text()
    labels = re.findall(r"^\\newlabel\{((?:eqn|lem|thm|prop):\w+)\}\{\{(\d+)\}", aux, re.M)
    if sorted((n, label) for label, n in labels) != expected:
        sys.exit("LaTeX labels or numbers differ from the index. Rebuild the paper and review.")

    names = []
    for n, _, cells in rows:
        links = re.findall(r"\[`([\w.]+)`\]\(\.\./UnifBest/(\w+)\.lean\)", cells)
        if not links or len(links) != len(cells.split(", ")):
            sys.exit(f"Missing or malformed Lean link for equation ({n}).")
        for name, module in links:
            path = ROOT / "UnifBest" / (module + ".lean")
            if name.split(".")[-1] not in path.read_text():
                sys.exit(f"Check the link for {name} in equation ({n}).")
            names.append(name)
    commands = "import UnifBest\n" + "".join(f"#check UnifBest.{name}\n" for name in names)
    run = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT, input=commands, text=True,
        stdout=subprocess.PIPE,
    )
    if run.returncode:
        sys.exit(run.stdout or "Lean failed to check the equation index.")
    print(f"Matched the source, {len(results)} results, {len(rows)} equations "
          f"and {len(names)} Lean references.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 check-paper.py ../unif_best.tex")
    check_paper(Path(sys.argv[1]))
