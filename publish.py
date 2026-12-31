"""Write the dashboard page and the notes it links to into dashboard-serve/obs/."""

import json
import math
import re
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parent.parent / "dashboard-serve" / "obs"
NOTES = ["README.md", "BRIDGE.md", "FOUNDATIONS.md", "UNIT.md", "LFUNCTION.md", "ELLIPTIC.md",
         "Basis.lean", "bridge/Bridge.lean", "unit/Unit.lean",
         "elliptic/results.json", "lfun/results.json", "lfun/rounding.json"]


def note_text(name):
    """Keep links outside the LAN selection on the private repository."""
    def rewrite(match):
        target = match.group(1)
        if target.split("#")[0] in NOTES or target.startswith(("#", "https:", "http:")):
            return match.group()
        return "](https://github.com/todorokitoyotaka/obs/blob/main/" + target + ")"

    return re.sub(r"\]\(([^)]+)\)", rewrite, (HERE / name).read_text())


def main():
    e = json.loads((HERE / "elliptic/results.json").read_text())
    l = json.loads((HERE / "lfun/results.json").read_text())
    b = json.loads((HERE / "bridge/results.json").read_text())
    def hardy(c):
        """Divide out |(sqrt N / 2 pi)^s Gamma(s)| on s = 1 + it, so |Z| = |L(1+it)|."""
        A = math.sqrt(c["N"]) / (2 * math.pi)
        g = lambda t: 1.0 if t == 0 else math.sqrt(math.pi * t / math.sinh(math.pi * t))
        return [z / (A * g(t)) for t, z in zip(c["t"], c["Z"])]

    for c in e["curves"]:
        c["Z"] = hardy(c)
    data = dict(
        bridge_tests=next(c["tests"] for c in b["cases"] if c["label"] == "税込 四捨五入 Python→JS"),
        curves=[{k: c[k] for k in ("label", "N", "root_number", "rank", "leading", "sturm", "zeros", "t", "Z")}
                | {"L_over_omega": c.get("L_over_omega")} for c in e["curves"]],
        sturm_checks=e["sturm_checks"],
        rounding=json.loads((HERE / "lfun/rounding.json").read_text()),
        sato_tate=e["sato_tate"],
        programs=[dict(p, name=name) for name, p in l["programs"].items()],
        characters=l["characters"])
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "data.js").write_text("const DATA = " + json.dumps(data, ensure_ascii=False, allow_nan=False) + ";\n")
    shutil.copyfile(HERE / "dashboard.html", OUT / "index.html")
    for name in NOTES:
        dest = OUT / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        if name.endswith(".md"):
            dest.write_text(note_text(name))
        else:
            shutil.copyfile(HERE / name, dest)
    print("wrote", OUT)


if __name__ == "__main__":
    main()
